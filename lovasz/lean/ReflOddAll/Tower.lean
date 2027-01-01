import ReflOddAll.Sums

/-! Cycles modulo a subgroup. `π : G → Q` has the kernel `⟨ζ⟩`, and `r` is an equivalence relation on `Q`. A
2-factor of `G` has level `d` if its cycles modulo `⟨ζ^d⟩` are the classes of `r`. If the level is not also
`d'`, a multiple of `d`, then for a prime divisor `p` of `d'/d` there is a function modulo `p` whose
differences are 0 along the edges of the 2-factor on one class. -/

namespace ReflOddAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore ReflOdd Finset
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q}
  {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {cq : Q → Q} {ζ : G} {col : G → G}
  {r : Setoid Q}

/-- The 2-factor `col` of `G` over the 2-factor `cq` of `Q`, where some hexagons of `cq` may be switched
back in some of their lifts; the cycles modulo `ζ^d` are the classes of `r`. -/
structure Lev (π : G →* Q) (a b c : G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) (ζ : G)
    (cq : Q → Q) (r : Setoid Q) (d : ℕ) (col : G → G) : Prop where
  valid : Valid a b c col
  inv : ∀ x, col (ζ ^ d * x) = col x
  uc : ∀ x, cq (π x) ≠ π c → col x ≠ c
  ub : ∀ x, cq (π x) ≠ π b → col x ≠ b
  ua : ∀ x, cq (π x) = π c ∨ InB (π a) (π b) (π c) g i neg (π x) → col x ≠ a
  al : ∀ x, Al (π a) (π b) cq (π x) → (∀ y, hx a b y = hx a b x → col y ≠ a) ∨
    ∀ y, hx a b y = hx a b x → col y ≠ b
  down : ∀ x y, (fac a b c col).Reachable x y → r (π x) (π y)
  up : ∀ x y, r (π x) (π y) → ∃ j : ℤ, (fac a b c col).Reachable ((ζ ^ d) ^ j * x) y

/-- A function that counts modulo `p` in the orbits of a cyclic group. -/
lemma exists_count [Finite G] (η : G) {p : ℕ} (hp : p ∣ orderOf η) :
    ∃ h : G → ZMod p, ∀ (t : ℤ) x, h (η ^ t * x) = h x + t := by
  let s : Setoid G := QuotientGroup.rightRel (Subgroup.zpowers η)
  have ex : ∀ x : G, ∃ t : ℤ, η ^ t * (Quotient.mk s x).out = x := fun x => by
    have h1 : s (Quotient.mk s x).out x := Quotient.exact (Quotient.out_eq _)
    have h2 := QuotientGroup.rightRel_apply.1 h1
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 h2
    exact ⟨t, by rw [ht, inv_mul_cancel_right]⟩
  choose e he using ex
  refine ⟨fun x => (e x : ZMod p), fun t x => ?_⟩
  have h1 : Quotient.mk s (η ^ t * x) = Quotient.mk s x := Quotient.sound (by
    refine QuotientGroup.rightRel_apply.2 ?_
    rw [mul_inv_rev, mul_inv_cancel_left, ← zpow_neg]; exact Subgroup.zpow_mem_zpowers _ _)
  have h2 := he (η ^ t * x)
  have h3 := he x
  rw [h1] at h2
  have h4 : η ^ (e (η ^ t * x) - (t + e x)) = 1 := by
    rw [zpow_sub, zpow_add, mul_inv_eq_one]
    refine mul_right_cancel (b := (Quotient.mk s x).out) ?_
    rw [h2, mul_assoc, h3]
  have h5 := (Int.natCast_dvd_natCast.2 hp).trans (orderOf_dvd_iff_zpow_eq_one.2 h4)
  have h6 := (ZMod.intCast_eq_intCast_iff_dvd_sub (t + e x) (e (η ^ t * x)) p).2 h5
  push_cast at h6
  change ((e (η ^ t * x) : ℤ) : ZMod p) = (e x : ℤ) + t
  rw [← h6, add_comm]

/-- **The next level.** -/
theorem Lev.next [Finite G] (I : Invs a b c) (hπ : Function.Surjective π)
    (hk : π.ker = Subgroup.zpowers ζ) (ba3 : (b * a) ^ 3 = 1) (H : Pts a b c D)
    (Hq : Pts (π a) (π b) (π c) (D.map π)) {d d' : ℕ} (d0 : 0 < d) (hdd : d ∣ d') (hd : d' ∣ orderOf ζ)
    (L : Lev π a b c g i neg ζ cq r d col)
    (hal : ∀ y, Al (π a) (π b) cq y → r y (y * (π b * π a)))
    (hno : ∀ (x : Q) (p : ℕ), p.Prime → p ∣ d' / d → ∀ f : G → ZMod p,
      (∀ (t : ℤ) x, f (ζ ^ t * x) = f x + t) → Zer hπ f a b c g i neg cq (fun y => r x y) → False) :
    Lev π a b c g i neg ζ cq r d' col := by
  have q0 : 0 < orderOf ζ := orderOf_pos ζ
  have d0' : 0 < d' := Nat.pos_of_dvd_of_pos hd q0
  obtain ⟨e, rfl⟩ := hdd
  have e0 : 0 < e := Nat.pos_of_mul_pos_left d0'
  rw [Nat.mul_div_cancel_left _ d0] at hno
  set F := fac a b c col with hF
  set η := ζ ^ d with hη
  have pη : ∀ t : ℤ, π (η ^ t) = 1 := fun t => by
    rw [← MonoidHom.mem_ker, hk, hη, ← zpow_natCast, ← zpow_mul]; exact Subgroup.zpow_mem_zpowers _ _
  have invz : ∀ (t : ℤ) x, col (η ^ t * x) = col x := by
    have h1 : ∀ (n : ℕ) x, col (η ^ n * x) = col x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro x; rw [pow_succ', mul_assoc, L.inv, ih]
    intro t x
    obtain ⟨n, rfl | rfl⟩ := t.eq_nat_or_neg
    · rw [zpow_natCast, h1]
    · have := h1 n (η ^ (-(n : ℤ)) * x)
      rw [← this, zpow_neg, zpow_natCast, mul_inv_cancel_left]
  have tr : ∀ (t : ℤ) {x y}, F.Reachable x y → F.Reachable (η ^ t * x) (η ^ t * y) := fun t x y h =>
    OddOverlap.reach_mul (invz t) h
  refine ⟨L.valid, fun x => ?_, L.uc, L.ub, L.ua, L.al, L.down, fun x y hxy => ?_⟩
  · have := invz e x
    rwa [zpow_natCast, hη, ← pow_mul] at this
  -- the numbers `t` for which `x` and `η^t x` are on one cycle modulo `η^e`
  let J : AddSubgroup ℤ :=
    { carrier := {t | ∃ j : ℤ, F.Reachable (η ^ (e * j) * x) (η ^ t * x)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {s t} hs ht => by
        obtain ⟨j, hj⟩ := hs
        obtain ⟨l, hl⟩ := ht
        have h1 := tr t hj
        have h2 := tr (e * j) hl
        rw [← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add] at h1 h2
        refine ⟨j + l, ?_⟩
        rw [show (e : ℤ) * (j + l) = e * j + e * l by ring, show s + t = t + s by ring]
        rw [show (t + e * j : ℤ) = e * j + t by ring] at h1
        exact h2.trans h1
      neg_mem' := fun {t} ht => by
        obtain ⟨j, hj⟩ := ht
        have h1 := tr (-t - e * j) hj
        rw [← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add] at h1
        refine ⟨-j, ?_⟩
        rw [show (-t - e * j + e * j : ℤ) = -t by ring, show (-t - e * j + t : ℤ) = e * -j by ring] at h1
        exact h1.symm }
  obtain ⟨n, hn⟩ : ∃ n : ℤ, J = AddSubgroup.zmultiples n := by
    obtain ⟨d, hd⟩ := (AddSubgroup.isAddCyclic J).exists_zsmul_surjective
    exact ⟨d, AddSubgroup.ext fun x => ⟨fun hx => by
      obtain ⟨n, hn⟩ := hd ⟨x, hx⟩
      exact ⟨n, congrArg Subtype.val hn⟩, fun hx => by
      obtain ⟨n, rfl⟩ := hx
      exact J.zsmul_mem d.2 n⟩⟩
  have hJ : ∀ t : ℤ, (∃ j : ℤ, F.Reachable (η ^ (e * j) * x) (η ^ t * x)) ↔ n ∣ t := fun t => by
    change t ∈ J ↔ _
    rw [hn, Int.mem_zmultiples_iff]
  obtain ⟨t, ht⟩ := L.up x y hxy
  by_cases hn1 : n.natAbs = 1
  · obtain ⟨j, hj⟩ := (hJ t).2 ((Int.isUnit_iff_natAbs_eq.2 hn1).dvd)
    refine ⟨j, ?_⟩
    rw [pow_mul, ← hη, ← zpow_natCast, ← zpow_mul]
    exact hj.trans ht
  exfalso
  have hne : n.natAbs ∣ e := by
    have h2 := (hJ e).1 ⟨1, by rw [mul_one]⟩
    simpa using Int.natAbs_dvd_natAbs.2 h2
  have pp := Nat.minFac_prime hn1
  set p := n.natAbs.minFac
  have : Fact p.Prime := ⟨pp⟩
  have hpe : p ∣ e := (Nat.minFac_dvd _).trans hne
  have hpn : (p : ℤ) ∣ n := Int.natCast_dvd.2 (Nat.minFac_dvd _)
  have ho : orderOf η = orderOf ζ / d := orderOf_pow_of_dvd d0.ne' ((Dvd.intro _ rfl).trans hd)
  obtain ⟨h, hh⟩ := exists_count η (p := p) (by
    rw [ho]
    exact hpe.trans ((Nat.dvd_div_iff_mul_dvd ((Dvd.intro _ rfl).trans hd)).2 hd))
  have un : ∀ {s t : ℤ}, F.Reachable (η ^ s * x) (η ^ t * x) → (s : ZMod p) = t := by
    intro s t h
    have h2 := tr (-s) h
    rw [← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add, neg_add_cancel] at h2
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub s t p).2 (hpn.trans ?_)
    have := (hJ (-s + t)).1 ⟨0, by rw [mul_zero]; exact h2⟩
    rwa [neg_add_eq_sub] at this
  let f : G → ZMod p := fun u => if hu : r (π x) (π u) then (((L.up x u hu).choose : ℤ) : ZMod p) else h u
  have val : ∀ {s : ℤ} {u}, F.Reachable (η ^ s * x) u → f u = s := fun {s u} hr => by
    have hu : r (π x) (π u) := by
      have := L.down _ _ hr
      rwa [map_mul, pη, one_mul] at this
    change (if hu : _ then _ else _) = _
    rw [dite_eq_left hu]
    exact un ((L.up x u hu).choose_spec.trans hr.symm)
  have fc : ∀ {u v}, r (π x) (π u) → F.Reachable u v → f u = f v := fun {u v} hu huv => by
    have h1 := (L.up x u hu).choose_spec
    rw [val h1, val (h1.trans huv)]
  have hf : ∀ (t : ℤ) u, f (η ^ t * u) = f u + t := fun t u => by
    by_cases hu : r (π x) (π u)
    · have h1 := (L.up x u hu).choose_spec
      have h2 := tr t h1
      rw [← mul_assoc, ← zpow_add] at h2
      rw [val h1, val h2]; push_cast; ring
    · have hu' : ¬ r (π x) (π (η ^ t * u)) := by rwa [map_mul, pη, one_mul]
      change (if hu : _ then _ else _) = (if hu : _ then _ else _) + _
      rw [dite_eq_right hu, dite_eq_right hu', hh]
  -- the sum over the lifts
  let f' : G → ZMod p := fun u => ∑ j ∈ range d, f (ζ ^ j * u)
  have f1 : ∀ u, f' (ζ * u) = f' u + 1 := fun u => by
    have h1 := sum_range_succ (fun j => f (ζ ^ j * u)) d
    have h2 := sum_range_succ' (fun j => f (ζ ^ j * u)) d
    have h3 := hf 1 u
    rw [zpow_one] at h3
    have h4 : f' (ζ * u) = ∑ j ∈ range d, f (ζ ^ (j + 1) * u) :=
      sum_congr rfl fun j _ => by rw [pow_succ, mul_assoc]
    rw [h4]
    rw [h1, ← hη, h3, pow_zero, one_mul] at h2
    push_cast at h2
    change _ = (∑ j ∈ range d, f (ζ ^ j * u)) + 1
    linear_combination -h2
  have f2 : ∀ (t : ℤ) u, f' (ζ ^ t * u) = f' u + t := by
    have h1 : ∀ (n : ℕ) u, f' (ζ ^ n * u) = f' u + n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => intro u; rw [pow_succ', mul_assoc, f1, ih]; push_cast; ring
    intro t u
    obtain ⟨n, rfl | rfl⟩ := t.eq_nat_or_neg
    · rw [zpow_natCast, h1]; push_cast; ring
    · have := h1 n (ζ ^ (-(n : ℤ)) * u)
      rw [← zpow_natCast, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul] at this
      rw [this]; push_cast; ring
  have pz : ∀ (j : ℕ) u, π (ζ ^ j * u) = π u := fun j u => by
    have : π (ζ ^ j) = 1 := by rw [← MonoidHom.mem_ker, hk]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    rw [map_mul, this, one_mul]
  have step : ∀ s, (s = a ∨ s = b ∨ s = c) → ∀ u, r (π x) (π u) → (∀ j : ℕ, col (ζ ^ j * u) ≠ s) →
      dif hπ f' s (π u) = 0 := fun s hs u hu h1 => by
    rw [dif_eq hπ hk f2, sub_eq_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    exact (fc (by rw [pz]; exact hu) (I.adj L.valid hs _ (h1 j).symm).reachable).symm
  refine hno (π x) p pp hpe f' f2 ⟨fun y hy h1 => ?_, fun y hy h1 => ?_, fun y hy h1 => ?_, fun y hy h1 => ?_⟩
  · obtain ⟨u, rfl⟩ := hπ y
    exact step c (by simp) u hy fun j => L.uc _ (by rwa [pz])
  · obtain ⟨u, rfl⟩ := hπ y
    exact step b (by simp) u hy fun j => L.ub _ (by rwa [pz])
  · obtain ⟨u, rfl⟩ := hπ y
    exact step a (by simp) u hy fun j => L.ua _ (by rwa [pz])
  · obtain ⟨u, rfl⟩ := hπ y
    have e1 : ∀ j, dif hπ f' b (π u * π (b * a) ^ j) =
        ∑ l ∈ range d, (f (ζ ^ l * u * (b * a) ^ j * b) - f (ζ ^ l * u * (b * a) ^ j)) := fun j => by
      rw [← map_pow, ← map_mul, dif_eq hπ hk f2]
      change (∑ l ∈ range d, _) - (∑ l ∈ range d, _) = _
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by simp only [mul_assoc]
    rw [sum_congr rfl fun j _ => e1 j, sum_comm]
    refine sum_eq_zero fun l _ => ?_
    set w := ζ ^ l * u with hw
    have pw : π w = π u := pz l u
    have hxj : ∀ j, hx a b (w * (b * a) ^ j) = hx a b w := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mul_assoc, ← mul_assoc, hx_a H, hx_b H, ih]
    have aj : ∀ j, Al (π a) (π b) cq (π (w * (b * a) ^ j)) ∧ r (π x) (π (w * (b * a) ^ j)) := by
      intro j
      induction j with
      | zero => rw [pow_zero, mul_one, pw]; exact ⟨h1, hy⟩
      | succ j ih =>
        rw [pow_succ, ← mul_assoc, map_mul _ (w * (b * a) ^ j), map_mul _ b]
        refine ⟨fun z hz => ih.1 z ?_, r.trans ih.2 (hal _ ih.1)⟩
        rw [hz]
        rw [← mul_assoc, hx_a Hq, hx_b Hq]
    rcases L.al w (by rw [pw]; exact h1) with h2 | h2
    · have h3 : ∀ j, f (w * (b * a) ^ j * b) = f (w * (b * a) ^ (j + 1)) := fun j => by
        have h4 : w * (b * a) ^ j * b = w * (b * a) ^ (j + 1) * a := by
          rw [pow_succ]; simp only [mul_assoc, I.a2, mul_one]
        rw [h4]
        exact (fc (aj _).2 (I.adj L.valid (by simp) _ (h2 _ (hxj _)).symm).reachable).symm
      simp only [h3]
      rw [sum_range_sub (fun j => f (w * (b * a) ^ j)), ba3, pow_zero, sub_self]
    · refine sum_eq_zero fun j _ => ?_
      rw [sub_eq_zero]
      exact (fc (aj _).2 (I.adj L.valid (by simp) _ (h2 _ (hxj _)).symm).reachable).symm

end ReflOddAll
