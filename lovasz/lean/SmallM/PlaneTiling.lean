import SmallM.Plane
import SmallM.Five
import Explicit.Ball

/-! The tiling group has the property `Pot`: a function on the edges with sum 0 at every hexagon and at every point defines an
action of the group on `W × ℤ/2`, as the relations hold for it. So `euler` holds for the tiling. -/

namespace SmallM

open HardCase OddOrders Sparse Finset
open NoChainLarge hiding cs
open Tiling (triM Few)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

section Lift
variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m} {W : Type} [Group W] (cs : CoxeterSystem (triM l m hl hm) W)

local notation "s0" => cs.simple 0
local notation "s1" => cs.simple 1
local notation "s2" => cs.simple 2

/-- the step `i` on `W × ℤ/2` -/
def fl (z : W → ZMod 2) (i : Fin 3) (x : W × ZMod 2) : W × ZMod 2 := (x.1 * cs.simple i, x.2 + if i = 1 then z x.1 else 0)

variable {z : W → ZMod 2} (hz : ∀ w : W, z (w * cs.simple 1) = z w)
include hz

lemma fl_fl (i : Fin 3) (x : W × ZMod 2) : fl cs z i (fl cs z i x) = x := by
  refine Prod.ext (by simp [fl]) ?_
  by_cases h : i = 1
  · subst h; simp only [fl, ite_true, hz]; linear_combination z2_add (z x.1)
  · simp [fl, h]

/-- the step as a permutation -/
def fp' (i : Fin 3) : Equiv.Perm (W × ZMod 2) := ⟨fl cs z i, fl cs z i, fl_fl cs hz i, fl_fl cs hz i⟩

omit hz in
lemma fl_ac (n : ℕ) (x : W × ZMod 2) : ((fun x => fl cs z 0 (fl cs z 2 x))^[n] x) = (x.1 * (s2 * s0) ^ n, x.2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [fl, pow_succ, mul_assoc]

omit hz in
lemma fl_cb (n : ℕ) (x : W × ZMod 2) : ((fun x => fl cs z 2 (fl cs z 1 x))^[n] x) =
    (x.1 * (s1 * s2) ^ n, x.2 + ∑ k ∈ range n, z (x.1 * (s1 * s2) ^ k)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, sum_range_succ]; simp [fl, pow_succ, mul_assoc, add_assoc]

omit hz in
lemma fl_ab (n : ℕ) (x : W × ZMod 2) : ((fun x => fl cs z 0 (fl cs z 1 x))^[n] x) =
    (x.1 * (s1 * s0) ^ n, x.2 + ∑ k ∈ range n, z (x.1 * (s1 * s0) ^ k)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, sum_range_succ]; simp [fl, pow_succ, mul_assoc, add_assoc]

omit hz in
theorem pot_tiling : Pot s0 s1 s2 m := by
  intro z hz h1 h2
  have co : ∀ i j (n : ℕ), ((fp' cs hz i * fp' cs hz j) ^ n : Equiv.Perm (W × ZMod 2)) = 1 ↔
      ∀ x, ((fun x => fl cs z i (fl cs z j x))^[n] x) = x := fun i j n => by
    rw [Equiv.ext_iff]
    refine forall_congr' fun x => ?_
    have : ((fp' cs hz i * fp' cs hz j) ^ n) x = (fun x => fl cs z i (fl cs z j x))^[n] x := by
      rw [← Equiv.Perm.iterate_eq_pow]; rfl
    rw [this]; rfl
  have flip : ∀ i j (n : ℕ), (fp' cs hz i * fp' cs hz j) ^ n = 1 → (fp' cs hz j * fp' cs hz i) ^ n = 1 := fun i j n h => by
    have e : ∀ i, (fp' cs hz i)⁻¹ = fp' cs hz i := fun i => rfl
    rw [← inv_inj, ← inv_pow, mul_inv_rev, e, e, inv_one, h]
  have sq : ∀ i, (fp' cs hz i * fp' cs hz i) ^ 1 = 1 := fun i => (co i i 1).2 fun x => fl_fl cs hz i x
  have e02 : (fp' cs hz 0 * fp' cs hz 2) ^ l = 1 := (co 0 2 l).2 fun x => by
    rw [fl_ac]
    have : (s2 * s0) ^ l = 1 := cs.simple_mul_simple_pow 2 0
    rw [this, mul_one]
  have e21 : (fp' cs hz 2 * fp' cs hz 1) ^ m = 1 := (co 2 1 m).2 fun x => by
    rw [fl_cb, h2, add_zero]
    have : (s1 * s2) ^ m = 1 := cs.simple_mul_simple_pow 1 2
    rw [this, mul_one]
  have e01 : (fp' cs hz 0 * fp' cs hz 1) ^ 3 = 1 := (co 0 1 3).2 fun x => by
    have h3 : (s1 * s0) ^ 3 = 1 := cs.simple_mul_simple_pow 1 0
    rw [fl_ab, h3, mul_one]
    refine Prod.ext rfl ?_
    have e : x.1 * (s1 * s0) ^ 2 = x.1 * s0 * s1 := by
      have : (s1 * s0) ^ 2 = (s1 * s0)⁻¹ := by rw [eq_inv_iff_mul_eq_one, ← pow_succ, h3]
      rw [this]; simp [mul_assoc]
    have h4 := h1 x.1
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, mul_one, pow_one, e, hz]
    rw [← mul_assoc]
    linear_combination h4
  have lift : (triM l m hl hm).IsLiftable (fp' cs hz) := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [sq 0, e01, e02, flip 0 1 3 e01, sq 1, flip 2 1 m e21, flip 0 2 l e02, e21, sq 2]
  let F : W →* Equiv.Perm (W × ZMod 2) := cs.lift ⟨fp' cs hz, lift⟩
  have Fs : ∀ i, F (cs.simple i) = fp' cs hz i := fun i => cs.lift_apply_simple lift i
  have F1 : ∀ w : W, (F w (1, 0)).1 = w⁻¹ := by
    intro w
    induction w using cs.simple_induction_left with
    | one => simp
    | mul_simple_left w i ih =>
      rw [map_mul, Equiv.Perm.mul_apply, Fs]
      change (F w (1, 0)).1 * cs.simple i = _
      rw [ih]; simp
  have key : ∀ w i, (F (w * cs.simple i)⁻¹ (1, 0)).2 = (F w⁻¹ (1, 0)).2 + if i = 1 then z w else 0 := fun w i => by
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, cs.inv_simple, Fs]
    change _ + (if i = 1 then z (F w⁻¹ (1, 0)).1 else 0) = _
    rw [F1, inv_inv]
  exact ⟨fun w => (F w⁻¹ (1, 0)).2, fun w => by simpa using key w 0, fun w => by simpa using key w 2, fun w => by simpa using key w 1⟩

end Lift

section Transfer
universe u
variable {l m : ℕ} {hl : 4 ≤ l} {hm : 5 ≤ m} {W : Type} [Group W] {cs : CoxeterSystem (triM l m hl hm) W}
variable {G : Type u} [Group G] {a b c : G} {π : W →* G} {R : ℕ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)

variable (cs) in
lemma pts_W : Pts (cs.simple 0) (cs.simple 1) (cs.simple 2) (Tiling.D cs) := by
  have h3 : (cs.simple 0 * cs.simple 1) ^ 3 = 1 := cs.simple_mul_simple_pow 0 1
  have i := cs.simple_mul_simple_self
  refine ⟨⟨i 0, i 1, ?_, Tiling.bD cs⟩, i 2, rfl, ?_, Tiling.a_notMem cs⟩
  · have : (cs.simple 0 * cs.simple 1 * cs.simple 0) * (cs.simple 1 * cs.simple 0 * cs.simple 1) = 1 := by
      rw [← h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [eq_inv_of_mul_eq_one_left this]; simp [mul_assoc]
  · rw [← cs.subgroup_closure_range_simple]
    congr 1; ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ, Fin.exists_fin_zero]
    simp only [eq_comm (a := x)]; simp

/-- a hexagon has at least six flags -/
lemma six_le {Γ : Type u} [Group Γ] {a b c : Γ} {D : Subgroup Γ} (H : Pts a b c D) {Λ : Finset Γ} (ha : ∀ w ∈ Λ, w * a ∈ Λ)
    (hb : ∀ w ∈ Λ, w * b ∈ Λ) {w : Γ} (hw : w ∈ Λ) : 6 ≤ (Λ.filter fun x => hx a b x = hx a b w).card := by
  have bb' : ∀ x : Γ, x ≠ x * b := fun x h => by
    have h1 : b = 1 := by simpa using h
    have h2 := H.ne3 x
    rw [h1, mul_one] at h2; exact h2 rfl
  have h1 : ∀ x ∈ Λ.filter (fun x => hx a b x = hx a b w), (QuotientGroup.mk x : Γ ⧸ D) ∈ tri a b D w := fun x hx =>
    (mem_tri_hx H).2 ⟨x, (mem_filter.1 hx).2, rfl⟩
  rw [card_eq_sum_card_fiberwise h1]
  have h2 := card_nsmul_le_sum (tri a b D w) (fun p => ((Λ.filter fun x => hx a b x = hx a b w).filter
    fun x : Γ => (QuotientGroup.mk x : Γ ⧸ D) = p).card) 2 fun p hp => by
      obtain ⟨x, h0, h1, rfl⟩ : ∃ x ∈ Λ, hx a b x = hx a b w ∧ (QuotientGroup.mk x : Γ ⧸ D) = p := by
        simp only [tri, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨w, hw, rfl, rfl⟩
        · exact ⟨w * a, ha _ hw, hx_a H w, rfl⟩
        · exact ⟨w * b * a, ha _ (hb _ hw), (hx_a H _).trans (hx_b H w), rfl⟩
      rw [← card_pair (bb' x)]
      refine card_le_card fun z hz => ?_
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.2 ⟨mem_filter.2 ⟨h0, h1⟩, rfl⟩
      · exact mem_filter.2 ⟨mem_filter.2 ⟨hb _ h0, (hx_b H x).trans h1⟩, H.pb x⟩
  rw [H.tri_card] at h2
  exact h2

variable [Fintype G]

/-- **The planar bound**: the hexagons that meet a set `C` in a small ball, counted by flags, with the points of `B` on
them. -/
theorem meet3 (S : Tiling.Qi cs a b c π R) (H : Pts a b c 𝔻) (oa : 5 ≤ orderOf (a * c)) (ob : orderOf (b * c) = m) {r : ℕ}
    (hr : 2 * (r + 1) ≤ R) {B C : Finset (G ⧸ 𝔻)} (hC : C ⊆ Tiling.Ps.Ball cs b c π r)
    (hCB : C ⊆ B) (ho : ((1 : G) : G ⧸ 𝔻) ∈ C) :
    (∑ g ∈ univ.filter (fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C), (((tri a b 𝔻 g).filter fun p => p ∈ B).card - 1) + 6
      ≤ 6 * (Tiling.nxt a b 𝔻 B C).card) ∨
    ∑ g ∈ univ.filter (fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C), (((tri a b 𝔻 g).filter fun p => p ∈ B).card - 1) + 20
      ≤ 10 * (Tiling.nxt a b 𝔻 B C).card := by
  set Ω := univ.filter fun g => ∃ q ∈ tri a b 𝔻 g, q ∈ C with hΩ
  set K := Tiling.nxt a b 𝔻 B C with hK
  have k3 : ∑ g ∈ Ω, (((tri a b 𝔻 g).filter fun p => p ∈ B).card - 1) = ∑ g ∈ Ω, (((tri a b 𝔻 g).filter fun p => p ∈ K).card - 1) := by
    refine sum_congr rfl fun g hg => ?_
    congr 2
    ext p
    simp only [mem_filter, hK, Tiling.nxt, and_congr_right_iff]
    exact fun hp => ⟨fun h => ⟨h, g, hp, (mem_filter.1 hg).2⟩, fun h => h.1⟩
  rw [k3]
  have ho' : ((1 : G) : G ⧸ 𝔻) ∈ K := Tiling.mem_nxt (g := 1) (hCB ho) (by simp [tri]) (by simp [tri]) ho
  have hK0 := card_pos.2 ⟨_, ho'⟩
  -- the flags of hexagons with two points
  set Ω₂ := Ω.filter fun g => 2 ≤ ((tri a b 𝔻 g).filter fun p => p ∈ K).card with hΩ₂
  have m2 : ∀ {g}, g ∈ Ω₂ ↔ (∃ q ∈ tri a b 𝔻 g, q ∈ C) ∧ 2 ≤ ((tri a b 𝔻 g).filter fun p => p ∈ K).card := by simp [hΩ₂, hΩ]
  have ha2 : ∀ g ∈ Ω₂, g * a ∈ Ω₂ := fun g hg => by rw [m2, H.tri_a]; exact m2.1 hg
  have hb2 : ∀ g ∈ Ω₂, g * b ∈ Ω₂ := fun g hg => by rw [m2, H.tri_b]; exact m2.1 hg
  have e1 : ∑ g ∈ Ω, (((tri a b 𝔻 g).filter fun p => p ∈ K).card - 1) = ∑ g ∈ Ω₂, (((tri a b 𝔻 g).filter fun p => p ∈ K).card - 1) := by
    symm
    refine sum_subset (filter_subset _ _) fun g hg hg' => ?_
    have : ¬ 2 ≤ ((tri a b 𝔻 g).filter fun p => p ∈ K).card := fun h => hg' (mem_filter.2 ⟨hg, h⟩)
    omega
  rw [e1]
  set L := ∑ g ∈ Ω₂, (((tri a b 𝔻 g).filter fun p => p ∈ K).card - 1) with hL
  set F := Ω₂.filter fun g => ((g : G) : G ⧸ 𝔻) ∈ K with hF
  have e2 : L + Ω₂.card = 3 * F.card := by
    have h1 := Tiling.sum_flags H ha2 hb2 (fun _ p => p ∈ K)
    rw [hF, ← h1, hL, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun g hg => ?_
    have := (m2.1 hg).2; omega
  have e3 : Ω₂.card ≤ L := by
    rw [hL, card_eq_sum_ones]
    refine sum_le_sum fun g hg => ?_
    have := (m2.1 hg).2; omega
  -- the lifts
  have lift : ∀ g, ∃ w, g ∈ Ω₂ → π w = g ∧ ∀ y ∈ Tiling.T cs, Few cs (r + 1) (w * y) := fun g => by
    by_cases hg : g ∈ Ω₂
    · obtain ⟨p, h1, h2⟩ := (m2.1 hg).1
      obtain ⟨w, hw⟩ := S.lift_flag H ⟨p, h1, hC h2⟩
      exact ⟨w, fun _ => hw⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose lam lam1 using lift
  have lamF : ∀ g ∈ Ω₂, Few cs (r + 1) (lam g) := fun g hg => by simpa using (lam1 g hg).2 1 (one_mem _)
  have lama : ∀ g ∈ Ω₂, lam (g * a) = lam g * cs.simple 0 := fun g hg =>
    S.inj' (lamF _ (ha2 g hg)) ((lam1 g hg).2 _ (Tiling.aT cs)) (by omega)
      (by rw [(lam1 _ (ha2 g hg)).1, map_mul, (lam1 g hg).1, S.πa])
  have lamb : ∀ g ∈ Ω₂, lam (g * b) = lam g * cs.simple 1 := fun g hg =>
    S.inj' (lamF _ (hb2 g hg)) ((lam1 g hg).2 _ (Tiling.bT cs)) (by omega)
      (by rw [(lam1 _ (hb2 g hg)).1, map_mul, (lam1 g hg).1, S.πb])
  have laminj : Set.InjOn lam (Ω₂ : Set G) := fun x hx y hy h => by
    rw [← (lam1 x hx).1, ← (lam1 y hy).1, h]
  have hFs : F ⊆ Ω₂ := filter_subset _ _
  have HW := pts_W cs
  set Λ := Ω₂.image lam with hΛ
  set E := F.image lam with hE
  have cΛ : Λ.card = Ω₂.card := card_image_of_injOn laminj
  have cE : E.card = F.card := card_image_of_injOn (laminj.mono (by exact_mod_cast hFs))
  have Λa : ∀ w ∈ Λ, w * cs.simple 0 ∈ Λ := fun w hw => by
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hw
    rw [← lama g hg]; exact mem_image_of_mem _ (ha2 g hg)
  have Λb : ∀ w ∈ Λ, w * cs.simple 1 ∈ Λ := fun w hw => by
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hw
    rw [← lamb g hg]; exact mem_image_of_mem _ (hb2 g hg)
  have Eb : ∀ w ∈ E, w * cs.simple 1 ∈ E := fun w hw => by
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hw
    rw [← lamb g (hFs hg)]
    refine mem_image_of_mem _ (mem_filter.2 ⟨hb2 g (hFs hg), ?_⟩)
    rw [H.pb]; exact (mem_filter.1 hg).2
  -- the numbers of points and of hexagons
  have hn : (E.image fun w => (QuotientGroup.mk w : W ⧸ Tiling.D cs)).card ≤ K.card := by
    let f : G ⧸ 𝔻 → W ⧸ Tiling.D cs := fun p => if h : ∃ g ∈ F, ((g : G) : G ⧸ 𝔻) = p then QuotientGroup.mk (lam h.choose) else QuotientGroup.mk 1
    refine (card_le_card (t := K.image f) fun q hq => ?_).trans card_image_le
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hw
    refine mem_image.2 ⟨(g : G), (mem_filter.1 hg).2, ?_⟩
    have h : ∃ g' ∈ F, ((g' : G) : G ⧸ 𝔻) = (g : G) := ⟨g, hg, rfl⟩
    simp only [f, dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    obtain ⟨d, hd, h3⟩ := S.lift_unique hr (lamF _ (hFs h1)) (lamF _ (hFs hg)) (by
      rw [(lam1 _ (hFs h1)).1, (lam1 _ (hFs hg)).1]; exact h2)
    rw [h3]; exact (QuotientGroup.mk_mul_of_mem _ hd).symm
  have hh : 6 * (E.image (hx (cs.simple 0) (cs.simple 1))).card ≤ Ω₂.card := by
    have h1 : E.image (hx (cs.simple 0) (cs.simple 1)) ⊆ Λ.image (hx (cs.simple 0) (cs.simple 1)) :=
      image_subset_image (image_subset_image hFs)
    have h2 : ∀ k ∈ Λ.image (hx (cs.simple 0) (cs.simple 1)), 6 ≤ (Λ.filter fun x => hx (cs.simple 0) (cs.simple 1) x = k).card := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hk
      exact six_le HW Λa Λb hw
    have h3 := card_nsmul_le_sum _ _ 6 h2
    rw [← card_eq_sum_card_image, smul_eq_mul, cΛ] at h3
    have := card_le_card h1
    omega
  rcases E.eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty] at cE
    left; omega
  have ord : ∀ n : ℕ, 0 < n → n < 5 → (cs.simple 0 * cs.simple 2) ^ n ≠ 1 := fun n h1 h2 h => by
    have h3 := congrArg π h
    rw [map_pow, map_mul, map_one, S.πa, S.πc] at h3
    have := Nat.le_of_dvd h1 (orderOf_dvd_of_pow_eq_one h3); omega
  have hGW : NoShort (cs.simple 0) (cs.simple 1) (Tiling.D cs) := by
    obtain ⟨c1, c2, c3, c4⟩ := Tiling.no_chain cs ord
    intro L h0 h4 hx h
    match L, h0, h4, hx, h with
    | [x₁], _, _, hx, h => exact c1 x₁ (hx _ (by simp)).1 (by simpa using h)
    | [x₁, x₂], _, _, hx, h =>
      exact c2 x₁ x₂ (hx _ (by simp)).1 (hx _ (by simp)).1 (hx x₁ (by simp)).2.1 (by simpa [mul_assoc] using h)
    | [x₁, x₂, x₃], _, _, hx, h =>
      exact c3 x₁ x₂ x₃ (hx _ (by simp)).1 (hx _ (by simp)).1 (hx _ (by simp)).1 (hx _ (by simp)).2 (hx _ (by simp)).2
        (hx _ (by simp)).2 (by simpa [mul_assoc] using h)
    | [x₁, x₂, x₃, x₄], _, _, hx, h =>
      exact c4 x₁ x₂ x₃ x₄ (hx _ (by simp)).1 (hx _ (by simp)).1 (hx _ (by simp)).1 (hx _ (by simp)).1 (hx _ (by simp)).2
        (hx _ (by simp)).2 (hx _ (by simp)).2 (hx _ (by simp)).2 (by simpa [mul_assoc] using h)
  have hk : ∀ k, 0 < k → k < m → (cs.simple 1 * cs.simple 2) ^ k ≠ 1 ∧ (cs.simple 1 * cs.simple 2) ^ k ≠ cs.simple 1 := by
    intro k h1 h2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h3 := congrArg π h
      rw [map_pow, map_mul, map_one, S.πb, S.πc] at h3
      have := Nat.le_of_dvd h1 (orderOf_dvd_of_pow_eq_one h3); omega
    · have h3 := congrArg cs.lengthParity h
      rw [map_pow, map_mul, cs.lengthParity_simple, cs.lengthParity_simple] at h3
      have e : (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1) = 1 := by decide
      rw [e, one_pow] at h3
      exact absurd h3 (by decide)
  have h1 := pr_card HW Eb
  have h2 := euler (m := m) HW hGW (cs.simple_mul_simple_pow 1 2 : (cs.simple 1 * cs.simple 2) ^ m = 1) (by omega) hk (pot_tiling cs) Eb h0
    rfl rfl rfl
  rcases h2 with h2 | h2
  · left; omega
  · right; omega

end Transfer

end SmallM
