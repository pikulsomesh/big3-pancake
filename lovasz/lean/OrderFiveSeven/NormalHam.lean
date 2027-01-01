import OrderFiveSeven.FinLoop
import OrderFiveSeven.SixHam

/-! |ac| = |bc| = 7: a closed walk `w = a x₀ a x₁ ⋯` of a quotient. If the powers of `w` are a normal subgroup `N`, a forest around the walk
in `G/N` gives a Hamilton cycle of `G`. (`SixHam.lean` is the case `w = (abacac)²`.) -/

namespace OrderFiveSeven

universe u

open HardCase OrderSix PathTheorem Finset
open OrderFive (HC)

/-- `⟨b, c⟩` and its conjugate by `a` meet in 1, if the relations `R` exclude all words `a d a d' = 1` -/
def ovA : List (List ℕ) := (((List.range 14).flatMap fun x => (List.range 14).map fun y => (x, y)).filter fun p =>
  (Nat.blt 0 p.1 && Nat.blt 0 p.2) && Nat.beq (Nat.mod (Nat.add p.1 p.2) 2) 0).map fun p => ovW p.1 p.2

lemma free_of_cert {H : Type u} [Group H] [Fintype H] {a b c : H} {χ : H →* ℤˣ} (I : TheoremD.Invs a b c) (X : Odd3 χ a b c) (h3 : (a * b) ^ 3 = 1)
    (hl : orderOf (a * c) = 7) (hm : orderOf (b * c) = 7) {R : List (List ℕ)} (hR : ∀ v ∈ R, ev a b c v = 1) {cs : List ED}
    (hC : bcL R ovA cs = true) : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1 := by
  by_contra hfree
  push Not at hfree
  obtain ⟨d, hd, hd', hd1⟩ := hfree
  obtain ⟨x, hx, e⟩ := exists_dw I (by rw [hm]; norm_num) hd
  obtain ⟨y, hy, e'⟩ := exists_dw I (by rw [hm]; norm_num) (inv_mem hd')
  rw [hm] at hx hy
  have e1 : ev a b c (ovW x y) = 1 := by
    rw [ovW, ev_cons, ev_append, ev_cons, e, e', let0]; group
  have hlt : ∀ g ∈ ovW x y, g < 3 := by
    intro g hg
    simp only [ovW, List.mem_cons, List.mem_append] at hg
    rcases hg with rfl | hg | rfl | hg
    exacts [by norm_num, dw_lt3 x hx g hg, by norm_num, dw_lt3 y hy g hg]
  have hp := even_of_one X hlt e1
  have hx0 : x ≠ 0 := fun h => hd1 (by rw [← e, h]; simp [ev_dw])
  have hy0 : y ≠ 0 := fun h => hd1 (by
    have h1 : (a * d * a)⁻¹ = 1 := by rw [← e', h]; simp [ev_dw]
    have h2 : a * d * a = 1 := inv_eq_one.1 h1
    have h3 : d = a * (a * d * a) * a := by
      rw [show a * (a * d * a) * a = (a * a) * d * (a * a) by group, I.a2]; simp
    rw [h3, h2, mul_one, I.a2])
  have hmem : ovW x y ∈ ovA := by
    refine List.mem_map.2 ⟨(x, y), List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩⟩, ?_⟩, rfl⟩
    have hxy : (x + y) % 2 = 0 := by
      have h1 : (dw x).length % 2 = x % 2 := by simp [dw]
      have h2 : (dw y).length % 2 = y % 2 := by simp [dw]
      rw [evenL, Nat.beq_eq] at hp
      have h4 : (ovW x y).length = (dw x).length + (dw y).length + 2 := by simp [ovW]; omega
      change (ovW x y).length % 2 = 0 at hp
      omega
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
    exact ⟨⟨Nat.pos_of_ne_zero hx0, Nat.pos_of_ne_zero hy0⟩, hxy⟩
  obtain ⟨C, hC⟩ := bcL_spec hC hmem
  refine bc_false (a := a) hm (ed_spec I (base_ok I h3 hl hm) hC fun u hu => ?_)
  rcases List.mem_append.1 hu with hu | hu
  exacts [hR u hu, by rw [List.mem_singleton.1 hu]; exact e1]

lemma sign_wL {xs : List ℕ} (h : ∀ x ∈ xs, x = 1 ∨ x = 2) : ev (-1 : ℤˣ) (-1) (-1) (wL xs) = 1 := by
  induction xs with
  | nil => simp [wL]
  | cons x xs ih =>
    have h1 := ih fun y hy => h y (by simp [hy])
    rw [show wL (x :: xs) = 0 :: x :: wL xs from rfl, ev_cons, ev_cons, h1]
    rcases h x (by simp) with rfl | rfl <;> simp

/-- the walk as a word -/
lemma walk_wL {G : Type u} [Group G] {a b c : G} {xs : List ℕ} (f1 : ∀ x ∈ xs, x = 1 ∨ x = 2) :
    HardCase.walk a (lx b c xs) xs.length = ev a b c (wL xs) := by
  have key : ∀ i ≤ xs.length, HardCase.walk a (lx b c xs) i = ev a b c (lpt xs i) := by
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
  rw [key _ le_rfl, lpt, List.take_length]

/-- what holds in the quotient -/
structure QuotH {H : Type u} [Group H] (a b c : H) (χ : H →* ℤˣ) : Prop where
  I : TheoremD.Invs a b c
  X : Odd3 χ a b c
  gen : Subgroup.closure {a, b, c} = ⊤
  h3 : (a * b) ^ 3 = 1
  hl : orderOf (a * c) = 7
  hm : orderOf (b * c) = 7

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ}

theorem normal_hamilton (O : OkS a b c 7 7) (O' : OkS b a c 7 7) (L : Loop a b c χ) {xs : List ℕ} (hxs : ∀ x ∈ xs, x = 1 ∨ x = 2)
    (hN : (Subgroup.zpowers (ev a b c (wL xs))).Normal)
    (hQ : ∀ {H : Type u} [Group H] [Fintype H] {a' b' c' : H} {χ' : H →* ℤˣ}, QuotH a' b' c' χ' →
      (∀ w, ev a b c w = 1 → ev a' b' c' w = 1) → ev a' b' c' (wL xs) = 1 → ∀ D, D = Subgroup.closure {b', c'} →
      (∀ s, ev a b c (wL xs) = s ^ 2 → Even (Nat.card (H ⧸ D))) → LoopForest a' b' c' D xs) : HC a b c := by
  classical
  have I := O.I
  have X : Odd3 χ a b c := ⟨L.xa, L.xb, L.xc⟩
  have two : ∀ {x : G}, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun h h' => orderOf_eq_prime (by rwa [pow_two]) h'
  have ia := inv_eq_of_mul_eq_one_left I.a2
  have ib := inv_eq_of_mul_eq_one_left I.b2
  have ic := inv_eq_of_mul_eq_one_left I.c2
  obtain ⟨w, hw⟩ : ∃ w, w = ev a b c (wL xs) := ⟨_, rfl⟩
  rw [← hw] at hN
  let N := Subgroup.zpowers w
  let φ : G →* G ⧸ N := QuotientGroup.mk' N
  have hk : φ.ker = N := QuotientGroup.ker_mk' N
  have hφ : Function.Surjective φ := QuotientGroup.mk'_surjective N
  have xw : χ w = 1 := by
    rw [hw, ev_map, L.xa, L.xb, L.xc]; exact sign_wL hxs
  have xN : ∀ n ∈ N, χ n = 1 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [map_zpow, xw, one_zpow]
  -- conjugates of elements of `N` are powers
  have con : ∀ n ∈ N, ∀ g : G, ∃ j : ℤ, g * n * g⁻¹ = n ^ j := by
    intro n hn g
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hN.conj_mem w (Subgroup.mem_zpowers w) g)
    exact ⟨j, by rw [← conj_zpow, ← hj, ← zpow_mul, ← zpow_mul, mul_comm]⟩
  have hND : ∀ n ∈ N, n ∈ Subgroup.closure {b, c} → n = 1 := by
    intro n hn hd
    obtain ⟨j, hj⟩ := con n hn a
    rw [ia] at hj
    exact O.free n hd (by rw [hj]; exact Subgroup.zpow_mem _ hd j)
  have hND' : ∀ n ∈ N, n ∈ Subgroup.closure {a, c} → n = 1 := by
    intro n hn hd
    obtain ⟨j, hj⟩ := con n hn b
    rw [ib] at hj
    exact O'.free n hd (by rw [hj]; exact Subgroup.zpow_mem _ hd j)
  have mem : ∀ {x : G}, φ x = 1 ↔ x ∈ N := fun {x} => ⟨fun h => hk.le (MonoidHom.mem_ker.2 h), fun h => MonoidHom.mem_ker.1 (hk.ge h)⟩
  have ord : ∀ {x : G}, orderOf x = 7 → x ∉ N → orderOf (φ x) = 7 := by
    intro x hx hn
    refine orderOf_eq_prime (p := 7) (hp := ⟨by norm_num⟩) ?_ fun h => hn (mem.1 h)
    rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
  have nac : a * c ∉ N := fun h => by
    have := hND' _ h (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    have h2 := O.hl; rw [this, orderOf_one] at h2; norm_num at h2
  have nbc : b * c ∉ N := fun h => by
    have := hND _ h (mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    have h2 := O.hm; rw [this, orderOf_one] at h2; norm_num at h2
  have nab : a * b ∉ N := fun h => by
    obtain ⟨j, hj⟩ := con _ h c
    rw [ic] at hj
    have h3 : (a * b) ^ (3 : ℤ) = 1 := by exact_mod_cast O.h3
    have h4 : (a * b) ^ j = (a * b) ^ (j % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv j 3, zpow_add, zpow_mul, h3, one_zpow, mul_one]
    rw [h4] at hj
    have h5 := Int.emod_nonneg j (by norm_num : (3 : ℤ) ≠ 0)
    have h6 := Int.emod_lt_of_pos j (by norm_num : (0 : ℤ) < 3)
    generalize j % 3 = i at *
    interval_cases i
    · rw [zpow_zero] at hj
      have : a * b = 1 := by
        have h7 : a * b = c * (c * (a * b) * c) * c := by
          rw [show c * (c * (a * b) * c) * c = (c * c) * (a * b) * (c * c) by group, I.c2]; simp
        rw [h7, hj, mul_one, I.c2]
      exact I.ab ((eq_inv_of_mul_eq_one_left this).trans ib)
    · rw [zpow_one] at hj
      refine runL_spec O.toOk dih42 (by simp) (w := [[2, 0, 1, 2, 1, 0]]) (by simp) ?_
      intro v hv; rw [List.mem_singleton.1 hv]
      have : c * (a * b) * c * (b * a) = 1 := by
        rw [hj, show a * b * (b * a) = a * (b * b) * a by group, I.b2, mul_one, I.a2]
      simpa [ev_cons, mul_assoc] using this
    · have h7 : (a * b) ^ (2 : ℤ) = (a * b)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_; rw [← zpow_add_one]; exact h3
      rw [h7] at hj
      refine runL_spec O.toOk dih42 (by simp) (w := [[2, 0, 1, 2, 0, 1]]) (by simp) ?_
      intro v hv; rw [List.mem_singleton.1 hv]
      have : c * (a * b) * c * (a * b) = 1 := by rw [hj, inv_mul_cancel]
      simpa [ev_cons, mul_assoc] using this
  have ne1 : ∀ {x : G}, χ x = -1 → φ x ≠ 1 := fun h h' => by
    have := xN _ (mem.1 h'); rw [h] at this; exact absurd this (by decide)
  have ne : ∀ {x y : G}, y * y = 1 → x * y ∉ N → φ x ≠ φ y := fun h h1 h2 => h1 (mem.1 (by rw [map_mul, h2, ← map_mul, h, map_one]))
  have IQ : TheoremD.Invs (φ a) (φ b) (φ c) :=
    ⟨by rw [← map_mul, I.a2, map_one], by rw [← map_mul, I.b2, map_one], by rw [← map_mul, I.c2, map_one],
      ne1 L.xa, ne1 L.xb, ne1 L.xc, ne I.b2 nab, ne I.c2 nac, ne I.c2 nbc⟩
  let χ' : G ⧸ N →* ℤˣ := QuotientGroup.lift N χ xN
  have XQ : Odd3 χ' (φ a) (φ b) (φ c) := ⟨L.xa, L.xb, L.xc⟩
  have hgenQ : Subgroup.closure {φ a, φ b, φ c} = ⊤ := by
    have h1 := congrArg (Subgroup.map φ) L.gen
    rwa [MonoidHom.map_closure, Subgroup.map_top_of_surjective φ hφ, Set.image_insert_eq, Set.image_pair] at h1
  have hwQ : ev (φ a) (φ b) (φ c) (wL xs) = 1 := by rw [← ev_map, ← hw]; exact mem.2 (Subgroup.mem_zpowers w)
  have hDQ : (Subgroup.closure {b, c}).map φ = Subgroup.closure {φ b, φ c} := by rw [MonoidHom.map_closure, Set.image_pair]
  have : Fintype (G ⧸ N) := Fintype.ofFinite _
  obtain ⟨W, h4, S, hS, hS'⟩ := hQ (a' := φ a) (b' := φ b) (c' := φ c) (χ' := χ')
    ⟨IQ, XQ, hgenQ, by rw [← map_mul, ← map_pow, O.h3, map_one], by rw [← map_mul]; exact ord O.hl nac, by rw [← map_mul]; exact ord O.hm nbc⟩
    (fun w h => by rw [← ev_map, h, map_one]) hwQ _ hDQ (fun s hs => even_quot_sq (by rw [hw, hs]) hN hND L.even)
  have hl : lx (φ b) (φ c) xs = φ ∘ lx b c xs := by
    funext i; simp only [Function.comp, lx]; split_ifs <;> rfl
  rw [hl] at W hS hS'
  refine NormalLift.hamilton_of_loop_forest (two I.a2 I.a1) (two I.b2 I.b1) (two I.c2 I.c1) I.ab I.ac I.bc O.h3 φ hφ
    (fun n hn => hND n (hk.le hn)) xs.length (lx b c xs) (lx_mem xs) W ?_ h4 hS hS'
  rw [hk, walk_wL hxs, ← hw]

/-- `w` is inverted or fixed by `a`, `b` and `c` -/
lemma normal_of_conj {w : G} (hgen : Subgroup.closure {a, b, c} = ⊤)
    (h : ∀ x ∈ ({a, b, c} : Set G), x * x = 1 ∧ (x * w * x * w = 1 ∨ x * w * x = w)) : (Subgroup.zpowers w).Normal := by
  have key : ∀ g ∈ Subgroup.closure {a, b, c}, g * w * g⁻¹ = w ∨ g * w * g⁻¹ = w⁻¹ := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨h1, h2⟩ := h x hx
      rw [inv_eq_of_mul_eq_one_left h1]
      exact h2.symm.imp_right eq_inv_of_mul_eq_one_left
    | one => left; simp
    | mul x y _ _ hx hy =>
      rw [show x * y * w * (x * y)⁻¹ = x * (y * w * y⁻¹) * x⁻¹ by group]
      rcases hy with h | h <;> rw [h]
      · exact hx
      · rw [← conj_inv]
        rcases hx with h | h <;> rw [h]
        exacts [Or.inr rfl, Or.inl (inv_inv _)]
    | inv x _ hx =>
      rw [inv_inv]
      rcases hx with h | h
      · left
        calc x⁻¹ * w * x = x⁻¹ * (x * w * x⁻¹) * x := by rw [h]
          _ = _ := by group
      · right
        calc x⁻¹ * w * x = x⁻¹ * (x * w * x⁻¹)⁻¹ * x := by rw [h, inv_inv]
          _ = _ := by group
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
  rw [← conj_zpow]
  rcases key g (by rw [hgen]; trivial) with h | h <;> rw [h]
  · exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers w) k
  · exact Subgroup.zpow_mem _ (inv_mem (Subgroup.mem_zpowers w)) k

/-- **A finite quotient.** The relations `R` give that the walk generates a normal subgroup, and the table for the quotient has a forest. -/
theorem quot_side {A : OrderFive.Data} (O : OkS a b c 7 7) (O' : OkS b a c 7 7) (L : Loop a b c χ) {R : List (List ℕ)} {xs S reps : List ℕ}
    (hN : (Subgroup.zpowers (ev a b c (wL xs))).Normal) {cs : List ED} (hov : bcL (R ++ [wL xs]) ovA cs = true)
    (hA : A.Ok (base 7 7 ++ (R ++ [wL xs])) [[1], [2]]) (F : finL A xs S reps = true) (hw : closeB A xs = true)
    (hC : ∃ cs, runL 7 7 (R ++ [wL xs]) (((repW reps).filter (okP [])).map fun w => [w]) cs = true) (hR : ∀ w ∈ R, ev a b c w = 1) :
    HC a b c := by
  have f1 : ∀ x ∈ xs, x = 1 ∨ x = 2 := by
    have F' := F
    simp only [finL, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq] at F'
    exact F'.1.1
  refine normal_hamilton O O' L f1 hN fun {H} _ _ a' b' c' χ' Q hev hw1 D hD _ => ?_
  have hR' := rel_snoc (fun v hv => hev v (hR v hv)) hw1
  have O1 : OkS a' b' c' 7 7 := ⟨⟨Q.I, Q.h3, Q.hl, Q.hm, free_of_cert Q.I Q.X Q.h3 Q.hl Q.hm hR' hov⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  rcases fin_loop O1 Q.X Q.gen hD hA F hw hC hR' with h | ⟨x, hx, -⟩
  exacts [h, absurd hx (by simp)]

end OrderFiveSeven

#print axioms OrderFiveSeven.quot_side
