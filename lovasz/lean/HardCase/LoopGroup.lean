import HardCase.Switch

/-! Group theory for `lovasz/ONE_CYCLE.md`: the dihedral group of the loop `(abac)ᵏ`. -/

namespace HardCase

open TheoremD hiding Good Good.const Good.connected

universe u

variable {G : Type u} [Group G] {a b c : G}

/-! ### Two involutions -/

section Dihedral
variable {x y : G}

lemma conj_zpow_right (hx : x * x = 1) (hy : y * y = 1) (n : ℤ) :
    y * (x * y) ^ n * y = (x * y) ^ (-n) := by
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have iy : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
  have h1 : y * (x * y) * y⁻¹ = (x * y)⁻¹ := by
    rw [mul_inv_rev, ix, iy, mul_assoc, mul_assoc, hy, mul_one]
  calc y * (x * y) ^ n * y = y * (x * y) ^ n * y⁻¹ := by rw [iy]
    _ = (y * (x * y) * y⁻¹) ^ n := (conj_zpow).symm
    _ = _ := by rw [h1, inv_zpow, zpow_neg]

lemma conj_zpow_left (hx : x * x = 1) (hy : y * y = 1) (n : ℤ) :
    x * (x * y) ^ n * x = (x * y) ^ (-n) := by
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have iy : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
  have h1 : x * (x * y) * x⁻¹ = (x * y)⁻¹ := by
    rw [mul_inv_rev, ix, iy, ← mul_assoc, hx, one_mul]
  calc x * (x * y) ^ n * x = x * (x * y) ^ n * x⁻¹ := by rw [ix]
    _ = (x * (x * y) * x⁻¹) ^ n := (conj_zpow).symm
    _ = _ := by rw [h1, inv_zpow, zpow_neg]

lemma zpow_mul_right (hx : x * x = 1) (hy : y * y = 1) (n : ℤ) :
    y * (x * y) ^ n = (x * y) ^ (-n) * y := by
  rw [← conj_zpow_right hx hy, mul_assoc _ y y, hy, mul_one]

lemma mem_dihedral (hx : x * x = 1) (hy : y * y = 1) {g : G} :
    g ∈ Subgroup.closure {x, y} ↔ ∃ n : ℤ, g = (x * y) ^ n ∨ g = (x * y) ^ n * y := by
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have iy : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
  have mx : x ∈ Subgroup.closure {x, y} := Subgroup.subset_closure (by simp)
  have my : y ∈ Subgroup.closure {x, y} := Subgroup.subset_closure (by simp)
  constructor
  · intro hg
    have hs : ∀ z ∈ ({x, y} : Set G), z⁻¹ = z ∧ ∀ g, (∃ n : ℤ, g = (x * y) ^ n ∨
        g = (x * y) ^ n * y) → ∃ n : ℤ, g * z = (x * y) ^ n ∨ g * z = (x * y) ^ n * y := by
      rintro z (rfl | rfl)
      · refine ⟨ix, ?_⟩
        rintro g ⟨n, rfl | rfl⟩
        · refine ⟨n + 1, Or.inr ?_⟩
          rw [zpow_add_one, mul_assoc, mul_assoc, hy, mul_one]
        · refine ⟨n - 1, Or.inl ?_⟩
          rw [zpow_sub_one, mul_inv_rev, ix, iy, mul_assoc]
      · refine ⟨iy, ?_⟩
        rintro g ⟨n, rfl | rfl⟩
        · exact ⟨n, Or.inr rfl⟩
        · exact ⟨n, Or.inl (by rw [mul_assoc, hy, mul_one])⟩
    induction hg using Subgroup.closure_induction_right with
    | one => exact ⟨0, Or.inl (by simp)⟩
    | mul_right g _ z hz h => exact (hs z hz).2 g h
    | mul_inv_cancel g _ z hz h => rw [(hs z hz).1]; exact (hs z hz).2 g h
  · rintro ⟨n, rfl | rfl⟩
    · exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ mx my) n
    · exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.mul_mem _ mx my) n) my

end Dihedral

/-! ### Parity -/

lemma odd_sq {χ : G →* ℤˣ} {s : G} (hs : χ s = -1) {M : Subgroup G} (hsM : s ∈ M) [Finite G] :
    Nat.card M = 2 * Nat.card (M ⊓ χ.ker : Subgroup G) := by
  classical
  have h1 : (M : Set G) = ((M ⊓ χ.ker : Subgroup G) : Set G) ∪
      (fun g => s * g) '' ((M ⊓ χ.ker : Subgroup G) : Set G) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_union, Subgroup.mem_inf, MonoidHom.mem_ker, Set.mem_image]
    constructor
    · intro hg
      rcases Int.units_eq_one_or (χ g) with h | h
      · exact Or.inl ⟨hg, h⟩
      · exact Or.inr ⟨s⁻¹ * g, ⟨M.mul_mem (M.inv_mem hsM) hg, by simp [hs, h]⟩, by simp⟩
    · rintro (h | ⟨g, h, rfl⟩)
      exacts [h.1, M.mul_mem hsM h.1]
  have h2 : Disjoint ((M ⊓ χ.ker : Subgroup G) : Set G)
      ((fun g => s * g) '' ((M ⊓ χ.ker : Subgroup G) : Set G)) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨g, h', rfl⟩
    have e1 : χ (s * g) = 1 := h.2
    have e2 : χ g = 1 := h'.2
    rw [map_mul, hs, e2] at e1
    exact absurd e1 (by decide)
  have h3 := Set.ncard_union_eq h2 (Set.toFinite _) (Set.toFinite _)
  rw [← h1, Set.ncard_image_of_injective _ (mul_right_injective s)] at h3
  have e : ∀ N : Subgroup G, (N : Set G).ncard = Nat.card N := fun N =>
    (Nat.card_coe_set_eq (N : Set G)).symm
  rw [e, e] at h3
  omega

/-- The data of `ONE_CYCLE.md`: involutions with `(ab)³ = 1` and a parity `χ` for which all
three are odd. -/
structure Par (a b c : G) (χ : G →* ℤˣ) : Prop where
  I : Invs a b c
  braid : a * b * a = b * a * b
  gen : Subgroup.closure {a, b, c} = ⊤
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1

/-- `t = abac`, one turn of the loop. -/
def turn (a b c : G) : G := a * b * a * c

/-- The dihedral group `E = ⟨aba, c⟩`. -/
def loopGroup (a b c : G) : Subgroup G := Subgroup.closure {a * b * a, c}

namespace Par

variable {χ : G →* ℤˣ} (P : Par a b c χ)
include P

lemma s2 : (a * b * a) * (a * b * a) = 1 := by
  have h1 : ∀ x : G, a * (a * x) = x := fun x => by rw [← mul_assoc, P.I.a2, one_mul]
  have h2 : ∀ x : G, b * (b * x) = x := fun x => by rw [← mul_assoc, P.I.b2, one_mul]
  simp [mul_assoc, h1, h2, P.I.a2]

lemma xs : χ (a * b * a) = -1 := by simp [P.xa, P.xb]
lemma xt : χ (turn a b c) = 1 := by simp [turn, P.xa, P.xb, P.xc]
lemma xbc : χ (b * c) = 1 := by simp [P.xb, P.xc]

omit P in
lemma turn_mem : turn a b c ∈ loopGroup a b c :=
  Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
omit P in
lemma c_mem : c ∈ loopGroup a b c := Subgroup.subset_closure (by simp)
omit P in
lemma s_mem : a * b * a ∈ loopGroup a b c := Subgroup.subset_closure (by simp)

lemma mem_loopGroup {g : G} : g ∈ loopGroup a b c ↔
    ∃ n : ℤ, g = turn a b c ^ n ∨ g = turn a b c ^ n * c := mem_dihedral P.s2 P.I.c2

lemma even_loopGroup : loopGroup a b c ⊓ χ.ker = Subgroup.zpowers (turn a b c) := by
  ext g
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, P.mem_loopGroup, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨⟨n, rfl | rfl⟩, h⟩
    · exact ⟨n, rfl⟩
    · rw [map_mul, map_zpow, P.xt, P.xc] at h
      exact absurd h (by simp)
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n, Or.inl rfl⟩, by rw [map_zpow, P.xt, one_zpow]⟩

lemma even_D : Subgroup.closure {b, c} ⊓ χ.ker = Subgroup.zpowers (b * c) := by
  ext g
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, mem_dihedral P.I.b2 P.I.c2, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨⟨n, rfl | rfl⟩, h⟩
    · exact ⟨n, rfl⟩
    · rw [map_mul, map_zpow, P.xbc, P.xc] at h
      exact absurd h (by simp)
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n, Or.inl rfl⟩, by rw [map_zpow, P.xbc, one_zpow]⟩

lemma ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left P.I.a2
lemma ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left P.I.b2
lemma ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left P.I.c2
lemma aa (x : G) : a * (a * x) = x := by rw [← mul_assoc, P.I.a2, one_mul]
lemma bb (x : G) : b * (b * x) = x := by rw [← mul_assoc, P.I.b2, one_mul]
lemma cc (x : G) : c * (c * x) = x := by rw [← mul_assoc, P.I.c2, one_mul]

lemma c_inv {s : G} (hs : s ∈ Subgroup.zpowers (turn a b c)) : c * s * c = s⁻¹ := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hs
  rw [← zpow_neg]; exact conj_zpow_right P.s2 P.I.c2 n

lemma s_inv {s : G} (hs : s ∈ Subgroup.zpowers (turn a b c)) :
    (a * b * a) * s * (a * b * a) = s⁻¹ := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hs
  rw [← zpow_neg]; exact conj_zpow_left P.s2 P.I.c2 n

lemma D_b_inv {s : G} (hs : s ∈ Subgroup.zpowers (b * c)) : b * s * b = s⁻¹ := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hs
  rw [← zpow_neg]; exact conj_zpow_left P.I.b2 P.I.c2 n

lemma D_c_inv {s : G} (hs : s ∈ Subgroup.zpowers (b * c)) : c * s * c = s⁻¹ := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hs
  rw [← zpow_neg]; exact conj_zpow_right P.I.b2 P.I.c2 n

/-- Induction on the point of an element, by left multiplication. -/
lemma left_ind (Q : G → Prop) (h1 : Q 1) (ha : ∀ g, Q g → Q (a * g)) (hb : ∀ g, Q g → Q (b * g))
    (hc : ∀ g, Q g → Q (c * g)) (g : G) : Q g := by
  have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [P.gen]; trivial
  have hs : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y ∧ ∀ g, Q g → Q (y * g) := by
    rintro y (rfl | rfl | rfl)
    exacts [⟨P.ia, ha⟩, ⟨P.ib, hb⟩, ⟨P.ic, hc⟩]
  induction hg using Subgroup.closure_induction_left with
  | one => exact h1
  | mul_left x hx y _ h => exact (hs x hx).2 y h
  | inv_mul_cancel x hx y _ h => rw [(hs x hx).1]; exact (hs x hx).2 y h

/-- **Lemma 1.** For an even number of points, no point meets both `E` and `Ea`. -/
lemma lemma1 [Finite G] (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))) {e : G}
    (he : e ∈ loopGroup a b c) : e * a ∉ Subgroup.closure {b, c} := by
  classical
  set D : Subgroup G := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  -- the case of an even `e`
  have key : ∀ s ∈ Subgroup.zpowers (turn a b c), s * a ∉ D := by
    intro s hs hx
    have hxs : χ s = 1 := by
      have : s ∈ loopGroup a b c ⊓ χ.ker := by rw [P.even_loopGroup]; exact hs
      exact this.2
    -- `x = sa` is an involution
    have hx2 : (s * a) * (s * a) = 1 := by
      obtain ⟨n, h | h⟩ := (mem_dihedral P.I.b2 P.I.c2).1 hx
      · have := congrArg χ h
        rw [map_mul, map_zpow, P.xbc, P.xa, hxs] at this
        exact absurd this (by simp)
      · rw [h]
        have := conj_zpow_right P.I.b2 P.I.c2 n
        calc _ = (b * c) ^ n * (c * (b * c) ^ n * c) := by simp only [mul_assoc]
          _ = 1 := by rw [this, ← zpow_add]; simp
    have ha' : a * s * a = s⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      calc a * s * a * s = s⁻¹ * ((s * a) * (s * a)) * s := by group
        _ = 1 := by rw [hx2]; simp
    have hc' := P.c_inv hs
    have hb' : b * s * b = s⁻¹ := by
      calc b * s * b = a * ((a * b * a) * (a * s * a) * (a * b * a)) * a := by
            simp only [mul_assoc, P.aa, P.I.a2, mul_one]
        _ = a * ((a * b * a) * s * (a * b * a))⁻¹ * a := by
            rw [ha']
            simp only [mul_inv_rev, P.ia, P.ib, mul_assoc]
        _ = s⁻¹ := by rw [P.s_inv hs, inv_inv, ha']
    have conj : ∀ y : G, y * y = 1 → y * s * y = s⁻¹ → ∀ n : ℤ, y * s ^ n = s ^ (-n) * y := by
      intro y hy h n
      have iy : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
      have : y * s ^ n * y⁻¹ = s ^ (-n) := by
        rw [← conj_zpow, iy, h, inv_zpow, zpow_neg]
      rw [← this]; group
    -- every point is `sⁿD`
    have hpt : ∀ g : G, ∃ n : ℤ, (g : G ⧸ D) = (s ^ n : G) := by
      have hsm : ∀ x y z : G, (y : G ⧸ D) = z → ((x * y : G) : G ⧸ D) = (x * z : G) :=
        fun x y z h => congrArg (x • ·) h
      refine P.left_ind _ ⟨0, by simp⟩ ?_ ?_ ?_
      · rintro g ⟨n, hn⟩
        refine ⟨-n - 1, ?_⟩
        rw [hsm a _ _ hn, conj a P.I.a2 ha' n]
        have : s ^ (-n) * a = s ^ (-n - 1) * (s * a) := by rw [zpow_sub_one]; group
        rw [this, QuotientGroup.mk_mul_of_mem _ hx]
      · rintro g ⟨n, hn⟩
        exact ⟨-n, by rw [hsm b _ _ hn, conj b P.I.b2 hb' n, QuotientGroup.mk_mul_of_mem _ hbD]⟩
      · rintro g ⟨n, hn⟩
        exact ⟨-n, by rw [hsm c _ _ hn, conj c P.I.c2 hc' n, QuotientGroup.mk_mul_of_mem _ hcD]⟩
    -- `s³ ∈ D`
    have hs3 : s ^ 3 ∈ D := by
      have hcomm : Commute s (s * a * b) := by
        have h1 : a * s = s⁻¹ * a := by rw [← ha']; simp only [mul_assoc, P.I.a2, mul_one]
        have h2 : b * s = s⁻¹ * b := by rw [← hb']; simp only [mul_assoc, P.I.b2, mul_one]
        have h3 : a * s⁻¹ = s * a := by
          rw [← ha']; simp only [mul_assoc, P.aa]
        rw [commute_iff_eq]
        calc s * (s * a * b) = s * (a * s⁻¹) * b := by rw [h3]; group
          _ = s * a * (s⁻¹ * b) := by group
          _ = s * a * b * s := by rw [← h2]; group
      have hab : (s⁻¹ * (s * a * b)) ^ 3 = 1 := by
        have h1 : s⁻¹ * (s * a * b) = a * b := by group
        have h2 : a * b * (a * b) * (a * b) = (a * b * a) * (b * a * b) := by
          simp only [mul_assoc]
        rw [h1, pow_succ, pow_two, h2, ← P.braid, P.s2]
      rw [(hcomm.inv_left).mul_pow, inv_pow, inv_mul_eq_one] at hab
      rw [hab]
      exact D.pow_mem (D.mul_mem hx hbD) 3
    have h3 : ∀ m : ℤ, ((s ^ (m + 3) : G) : G ⧸ D) = (s ^ m : G) := by
      intro m
      rw [zpow_add]
      exact QuotientGroup.mk_mul_of_mem _ (by exact_mod_cast hs3)
    have h3' : ∀ m q : ℤ, ((s ^ (m + 3 * q) : G) : G ⧸ D) = (s ^ m : G) := by
      intro m q
      rw [zpow_add, zpow_mul]
      exact QuotientGroup.mk_mul_of_mem _ (D.zpow_mem (by exact_mod_cast hs3) q)
    have hall : ∀ x : G ⧸ D, x = (1 : G) ∨ x = (s : G) ∨ x = (s ^ 2 : G) := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨n, hn⟩ := hpt g
      have h4 := h3' (n % 3) (n / 3)
      rw [Int.emod_add_mul_ediv] at h4
      rw [show (QuotientGroup.mk g : G ⧸ D) = (g : G ⧸ D) from rfl, hn, h4]
      have h5 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases h5 with h | h | h <;> rw [h]
      · left; simp
      · right; left; simp
      · right; right; norm_cast
    have := Fintype.ofFinite (G ⧸ D)
    rw [Nat.card_eq_fintype_card] at hv
    by_cases h1 : (s : G ⧸ D) = (1 : G)
    · have hs1 : s ∈ D := by
        have := QuotientGroup.eq.1 h1.symm; simpa using this
      have h2 : ((s ^ 2 : G) : G ⧸ D) = (1 : G) :=
        (QuotientGroup.eq.2 (by simpa using D.pow_mem hs1 2)).symm
      have : Fintype.card (G ⧸ D) = 1 := Fintype.card_eq_one_iff.2 ⟨(1 : G), fun x => by
        rcases hall x with h | h | h
        exacts [h, h.trans h1, h.trans h2]⟩
      rw [this] at hv; exact absurd hv (by decide)
    · have hn1 : s ∉ D := fun h => h1 (QuotientGroup.eq.2 (by simpa using D.inv_mem h))
      have hn2 : ((s ^ 2 : G) : G ⧸ D) ≠ (1 : G) := fun h => by
        have h2 : s ^ 2 ∈ D := by have := QuotientGroup.eq.1 h.symm; simpa using this
        apply hn1
        have : s = s ^ 3 * (s ^ 2)⁻¹ := by group
        rw [this]; exact D.mul_mem hs3 (D.inv_mem h2)
      have hn3 : ((s ^ 2 : G) : G ⧸ D) ≠ (s : G) := fun h => by
        have h2 := QuotientGroup.eq.1 h.symm
        apply hn1
        have : s = s⁻¹ * s ^ 2 := by group
        rw [this]; exact h2
      have : (Finset.univ : Finset (G ⧸ D)).card = 3 := Finset.card_eq_three.2
        ⟨(1 : G), (s : G), (s ^ 2 : G), Ne.symm h1, hn2.symm, hn3.symm, by
          ext x; simpa using hall x⟩
      rw [Finset.card_univ] at this
      rw [this] at hv; exact absurd hv (by decide)
  obtain ⟨n, rfl | rfl⟩ := P.mem_loopGroup.1 he
  · exact key _ (Subgroup.zpow_mem_zpowers _ n)
  · intro h
    apply key (c * (turn a b c ^ n * c)) ?_ ?_
    · rw [← mul_assoc, P.c_inv (Subgroup.zpow_mem_zpowers _ n)]
      exact Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers _ n)
    · rw [mul_assoc]; exact D.mul_mem hcD h

/-- (i): `a` inverts `⟨bc⟩ ∩ ⟨t⟩`. -/
lemma a_inv {s : G} (hs : s ∈ Subgroup.zpowers (turn a b c)) (hs' : s ∈ Subgroup.zpowers (b * c)) :
    a * s * a = s⁻¹ := by
  have h1 : a = b * (a * b * a) * b := by rw [P.braid]; simp only [mul_assoc, P.bb, P.I.b2, mul_one]
  have h2 := P.D_b_inv hs'
  have h3 := P.s_inv ((Subgroup.zpowers _).inv_mem hs)
  calc a * s * a = b * ((a * b * a) * (b * s * b) * (a * b * a)) * b := by
        conv_lhs => rw [h1]
        simp only [mul_assoc]
    _ = b * s * b := by rw [h2, h3, inv_inv, h2]
    _ = _ := h2

/-- (iii): if `|ac|` is odd, `a⟨bc⟩a ∩ ⟨t⟩` lies in `⟨bc⟩`. -/
lemma odd_mem (hl : Odd (orderOf (a * c))) {s : G} (hs : s ∈ Subgroup.zpowers (turn a b c))
    (hs' : a * s * a ∈ Subgroup.zpowers (b * c)) : s ∈ Subgroup.zpowers (b * c) := by
  set L := a * s * a with hL
  have h1 : c * L * c = L⁻¹ := P.D_c_inv hs'
  have h2 : (a * c * a) * L * (a * c * a) = L⁻¹ := by
    calc (a * c * a) * L * (a * c * a) = a * (c * s * c) * a := by
          rw [hL]; simp only [mul_assoc, P.aa]
      _ = L⁻¹ := by rw [P.c_inv hs, hL]; simp only [mul_inv_rev, P.ia, mul_assoc]
  have h3 : Commute ((c * a) ^ 2) L := by
    have e : (c * a) ^ 2 = c * (a * c * a) := by rw [pow_two]; simp only [mul_assoc]
    have h4 : (a * c * a) * L = L⁻¹ * (a * c * a) := by
      rw [← h2]; simp only [mul_assoc, P.aa, P.cc, P.I.a2, mul_one]
    have h5 : c * L⁻¹ = L * c := by
      have : c * L⁻¹ * c = L := by rw [← h1]; simp only [mul_assoc, P.cc, P.I.c2, mul_one]
      calc c * L⁻¹ = c * L⁻¹ * c * c := by simp only [mul_assoc, P.I.c2, mul_one]
        _ = L * c := by rw [this]
    rw [commute_iff_eq, e, mul_assoc, h4, ← mul_assoc, h5, mul_assoc]
  have h4 : Commute (c * a) L := by
    have ho : orderOf (c * a) = orderOf (a * c) := by
      rw [← orderOf_inv (a * c), mul_inv_rev, P.ia, P.ic]
    obtain ⟨q, hq⟩ := hl
    have : ((c * a) ^ 2) ^ (q + 1) = c * a := by
      rw [← pow_mul, show 2 * (q + 1) = orderOf (c * a) + 1 by omega, pow_succ, pow_orderOf_eq_one,
        one_mul]
    rw [← this]; exact h3.pow_left _
  have h5 : a * L * a = L⁻¹ := by
    have h6 : (c * a) * L = L * (c * a) := h4
    calc a * L * a = c * ((c * a) * L) * a := by simp only [mul_assoc, P.cc]
      _ = c * L * c := by rw [h6]; simp only [mul_assoc, P.I.a2, mul_one]
      _ = _ := h1
  have h6 : s = L⁻¹ := by rw [← h5, hL]; simp only [mul_assoc, P.aa, P.I.a2, mul_one]
  rw [h6]; exact Subgroup.inv_mem _ hs'

end Par

end HardCase
