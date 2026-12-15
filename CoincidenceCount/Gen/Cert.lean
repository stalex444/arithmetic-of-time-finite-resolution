module
public import CoincidenceCount.Gen.Count

@[expose] public section
/-!
# CoincidenceCount.Gen.Cert

THE WALK BOUND AND THE CHECKER, general, for a monic quartic `quartic c`.  Natural numbers and integers
only; the archimedean input is abstract here (a predicate `E` on states, closed under the three steps and
false at `0`, with a Boolean test `chk` that implies it).
  * `fullWalksG_eq_zero_of_closed`: a step-closed set of states not containing `0` has no walk to `0`.
  * `fullWalksG_weighted_bound`: the walk bound ON THE FULL GRAPH, with a weight function `u` supported
    on the live states (`q·(2u(s₀) + u(s₁) + u(s₋₁)) ≤ p·u(s)` at every live state): no matrix is formed.
  * `certOK` (a `Bool`) and `cert_bound`: the checker and its soundness; `ZnOf_le_of_cert`.
  * `root_lt_of_taylor`: every root `β` of the quartic in a linearly ordered field satisfies `B·β < A` when
    the four Taylor coefficients of the quartic at `A/B` are `> 0, ≥ 0, ≥ 0, ≥ 0` (integer checks `taylorOK`).
  * `ZnOf_lt_of_cert`: `ZnOf (quartic c) n < (4/β)ⁿ` for every positive root `β` and `n ≥ 1`.
-/

open Polynomial

namespace CoincidenceCount

/-! ## Dead states and the weighted bound -/

theorem fullWalksG_eq_zero_of_closed (c : St) (D : St → Prop) (hD0 : ¬ D 0)
    (hDs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → D s → D (stepG c s d)) :
    ∀ n s, D s → fullWalksG c n s = 0 := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have hne : s ≠ 0 := by
      rintro rfl
      exact hD0 hs
    rw [fullWalksG_zero, if_neg hne]
  | succ n ih =>
    intro s hs
    have h0 := ih _ (hDs s 0 (Or.inl rfl) hs)
    have h1 := ih _ (hDs s 1 (Or.inr (Or.inl rfl)) hs)
    have h2 := ih _ (hDs s (-1) (Or.inr (Or.inr rfl)) hs)
    simp [fullWalksG_succ, h0, h1, h2]

theorem fullWalksG_weighted_bound (c : St) (D L : St → Prop) (u : St → ℕ) (p q : ℕ)
    (hD : ∀ n s, D s → fullWalksG c n s = 0)
    (hLs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → L s → L (stepG c s d) ∨ D (stepG c s d))
    (hLu : ∀ s, L s →
      q * (2 * u (stepG c s 0) + u (stepG c s 1) + u (stepG c s (-1))) ≤ p * u s) :
    ∀ n s, (L s ∨ D s) → q ^ n * (fullWalksG c n s * u 0) ≤ p ^ n * u s := by
  intro n
  induction n with
  | zero =>
    intro s _
    rw [fullWalksG_zero]
    by_cases hs : s = 0
    · subst hs
      simp
    · simp [hs]
  | succ n ih =>
    intro s hs
    rcases hs with hs | hs
    · have i0 := ih _ (hLs s 0 (Or.inl rfl) hs)
      have i1 := ih _ (hLs s 1 (Or.inr (Or.inl rfl)) hs)
      have i2 := ih _ (hLs s (-1) (Or.inr (Or.inr rfl)) hs)
      have hineq := hLu s hs
      rw [fullWalksG_succ]
      calc q ^ (n + 1) * ((2 * fullWalksG c n (stepG c s 0) + fullWalksG c n (stepG c s 1)
              + fullWalksG c n (stepG c s (-1))) * u 0)
          = q * (2 * (q ^ n * (fullWalksG c n (stepG c s 0) * u 0))
              + q ^ n * (fullWalksG c n (stepG c s 1) * u 0)
              + q ^ n * (fullWalksG c n (stepG c s (-1)) * u 0)) := by ring
        _ ≤ q * (2 * (p ^ n * u (stepG c s 0)) + p ^ n * u (stepG c s 1)
              + p ^ n * u (stepG c s (-1))) :=
            Nat.mul_le_mul_left _
              (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 i0) i1) i2)
        _ = p ^ n * (q * (2 * u (stepG c s 0) + u (stepG c s 1) + u (stepG c s (-1)))) := by
            ring
        _ ≤ p ^ n * (p * u s) := Nat.mul_le_mul_left _ hineq
        _ = p ^ (n + 1) * u s := by ring
    · rw [hD (n + 1) s hs]
      simp

/-! ## The checker -/

def wtOf : List (St × ℕ) → St → ℕ
  | [], _ => 0
  | e :: l, s => if e.1 = s then e.2 else wtOf l s

def isLive : List (St × ℕ) → St → Bool
  | [], _ => false
  | e :: l, s => decide (e.1 = s) || isLive l s

theorem exists_of_isLive :
    ∀ (live : List (St × ℕ)) (s : St), isLive live s = true → ∃ e ∈ live, e.1 = s
  | [], s, h => by simp [isLive] at h
  | e :: l, s, h => by
    simp only [isLive, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨e, List.mem_cons.mpr (Or.inl rfl), h⟩
    · obtain ⟨e', he', h'⟩ := exists_of_isLive l s h
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

def okDead (chk : St → Bool) (trap : List St) (s : St) : Bool := decide (s ∈ trap) || chk s

def okLive (chk : St → Bool) (trap : List St) (live : List (St × ℕ)) (s : St) : Bool :=
  isLive live s || okDead chk trap s

def trapOK (c : St) (chk : St → Bool) (trap : List St) : Bool :=
  trap.all fun s =>
    okDead chk trap (stepG c s 0) && okDead chk trap (stepG c s 1)
      && okDead chk trap (stepG c s (-1))

def liveOK (c : St) (chk : St → Bool) (trap : List St) (live : List (St × ℕ)) (p q : ℕ) :
    Bool :=
  live.all fun e =>
    okLive chk trap live (stepG c e.1 0) && okLive chk trap live (stepG c e.1 1)
      && okLive chk trap live (stepG c e.1 (-1))
      && decide (q * (2 * wtOf live (stepG c e.1 0) + wtOf live (stepG c e.1 1)
            + wtOf live (stepG c e.1 (-1))) ≤ p * wtOf live e.1)

def certOK (c : St) (chk : St → Bool) (trap : List St) (live : List (St × ℕ)) (p q : ℕ) :
    Bool :=
  decide ((0 : St) ∉ trap) && trapOK c chk trap && liveOK c chk trap live p q
    && isLive live 0 && decide (0 < wtOf live 0)

theorem cert_bound (c : St) (E : St → Prop) (hE0 : ¬ E 0)
    (hEs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → E s → E (stepG c s d))
    (chk : St → Bool) (hchk : ∀ s, chk s = true → E s)
    (trap : List St) (live : List (St × ℕ)) (p q : ℕ)
    (hcert : certOK c chk trap live p q = true) (n : ℕ) :
    q ^ n * fullWalksG c n 0 ≤ p ^ n := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨h0, htrap⟩, hlive⟩, hz⟩, hu⟩ := hcert
  unfold trapOK at htrap
  unfold liveOK at hlive
  have hok : ∀ s, okDead chk trap s = true → (s ∈ trap ∨ E s) := by
    intro s h
    simp only [okDead, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (hchk s h)
  have hDs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → (s ∈ trap ∨ E s) →
      (stepG c s d ∈ trap ∨ E (stepG c s d)) := by
    intro s d hd hs
    rcases hs with hs | hs
    · have h := List.all_eq_true.mp htrap s hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨a0, a1⟩, a2⟩ := h
      rcases hd with rfl | rfl | rfl
      · exact hok _ a0
      · exact hok _ a1
      · exact hok _ a2
    · exact Or.inr (hEs s d hd hs)
  have hD0 : ¬ ((0 : St) ∈ trap ∨ E 0) := fun h => h.elim h0 hE0
  have hD := fullWalksG_eq_zero_of_closed c (fun s => s ∈ trap ∨ E s) hD0 hDs
  have hLprop : ∀ s, isLive live s = true →
      (okLive chk trap live (stepG c s 0) = true ∧ okLive chk trap live (stepG c s 1) = true
        ∧ okLive chk trap live (stepG c s (-1)) = true)
      ∧ q * (2 * wtOf live (stepG c s 0) + wtOf live (stepG c s 1)
            + wtOf live (stepG c s (-1))) ≤ p * wtOf live s := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := exists_of_isLive live s hs
    have h := List.all_eq_true.mp hlive e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨l0, l1⟩, l2⟩, hin⟩ := h
    exact ⟨⟨l0, l1, l2⟩, hin⟩
  have hokL : ∀ s, okLive chk trap live s = true →
      (isLive live s = true ∨ (s ∈ trap ∨ E s)) := by
    intro s h
    simp only [okLive, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (hok s h)
  have hLs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → isLive live s = true →
      (isLive live (stepG c s d) = true ∨ (stepG c s d ∈ trap ∨ E (stepG c s d))) := by
    intro s d hd hs
    obtain ⟨⟨l0, l1, l2⟩, -⟩ := hLprop s hs
    rcases hd with rfl | rfl | rfl
    · exact hokL _ l0
    · exact hokL _ l1
    · exact hokL _ l2
  have hLu : ∀ s, isLive live s = true →
      q * (2 * wtOf live (stepG c s 0) + wtOf live (stepG c s 1)
            + wtOf live (stepG c s (-1))) ≤ p * wtOf live s := fun s hs => (hLprop s hs).2
  have hb := fullWalksG_weighted_bound c (fun s => s ∈ trap ∨ E s)
    (fun s => isLive live s = true) (wtOf live) p q hD hLs hLu n 0 (Or.inl hz)
  have hb' : (q ^ n * fullWalksG c n 0) * wtOf live 0 ≤ p ^ n * wtOf live 0 := by
    calc (q ^ n * fullWalksG c n 0) * wtOf live 0
        = q ^ n * (fullWalksG c n 0 * wtOf live 0) := by ring
      _ ≤ p ^ n * wtOf live 0 := hb
  exact Nat.le_of_mul_le_mul_right hb' hu

theorem ZnOf_le_of_cert (c : St) (E : St → Prop) (hE0 : ¬ E 0)
    (hEs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → E s → E (stepG c s d))
    (chk : St → Bool) (hchk : ∀ s, chk s = true → E s)
    (trap : List St) (live : List (St × ℕ)) (p q : ℕ)
    (hcert : certOK c chk trap live p q = true) (n : ℕ) :
    q ^ n * ZnOf (quartic c) n ≤ p ^ n := by
  rw [ZnOf_quartic_eq_fullWalksG]
  exact cert_bound c E hE0 hEs chk hchk trap live p q hcert n

/-! ## Comparison with 4/β: every root of the quartic lies below a Taylor-positive point -/

def evq {K : Type*} [Field K] (c : St) (x : K) : K :=
  x ^ 4 + ((c.2.2.2 : ℤ) : K) * x ^ 3 + ((c.2.2.1 : ℤ) : K) * x ^ 2 + ((c.2.1 : ℤ) : K) * x
    + ((c.1 : ℤ) : K)

def taylorOK (c : St) (A B : ℤ) : Bool :=
  decide (0 < A ^ 4 + c.2.2.2 * A ^ 3 * B + c.2.2.1 * A ^ 2 * B ^ 2 + c.2.1 * A * B ^ 3
      + c.1 * B ^ 4)
    && decide (0 ≤ 4 * A ^ 3 + 3 * c.2.2.2 * A ^ 2 * B + 2 * c.2.2.1 * A * B ^ 2 + c.2.1 * B ^ 3)
    && decide (0 ≤ 6 * A ^ 2 + 3 * c.2.2.2 * A * B + c.2.2.1 * B ^ 2)
    && decide (0 ≤ 4 * A + c.2.2.2 * B)

theorem root_lt_of_taylor {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : St) (A B : ℤ) (h : taylorOK c A B = true) (β : K) (hroot : evq c β = 0) :
    (B : K) * β < (A : K) := by
  obtain ⟨c0, c1, c2, c3⟩ := c
  simp only [taylorOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have h0K : (0 : K) < (A : K) ^ 4 + (c3 : K) * (A : K) ^ 3 * (B : K)
      + (c2 : K) * (A : K) ^ 2 * (B : K) ^ 2 + (c1 : K) * (A : K) * (B : K) ^ 3
      + (c0 : K) * (B : K) ^ 4 := by exact_mod_cast h0
  have h1K : (0 : K) ≤ 4 * (A : K) ^ 3 + 3 * (c3 : K) * (A : K) ^ 2 * (B : K)
      + 2 * (c2 : K) * (A : K) * (B : K) ^ 2 + (c1 : K) * (B : K) ^ 3 := by exact_mod_cast h1
  have h2K : (0 : K) ≤ 6 * (A : K) ^ 2 + 3 * (c3 : K) * (A : K) * (B : K)
      + (c2 : K) * (B : K) ^ 2 := by exact_mod_cast h2
  have h3K : (0 : K) ≤ 4 * (A : K) + (c3 : K) * (B : K) := by exact_mod_cast h3
  by_contra hcon
  have hge : (A : K) ≤ (B : K) * β := not_lt.mp hcon
  obtain ⟨t, ht⟩ : ∃ t : K, t = (B : K) * β - (A : K) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact sub_nonneg.2 hge
  have key : evq (c0, c1, c2, c3) β * (B : K) ^ 4
      = ((A : K) ^ 4 + (c3 : K) * (A : K) ^ 3 * (B : K)
          + (c2 : K) * (A : K) ^ 2 * (B : K) ^ 2 + (c1 : K) * (A : K) * (B : K) ^ 3
          + (c0 : K) * (B : K) ^ 4)
        + (4 * (A : K) ^ 3 + 3 * (c3 : K) * (A : K) ^ 2 * (B : K)
          + 2 * (c2 : K) * (A : K) * (B : K) ^ 2 + (c1 : K) * (B : K) ^ 3) * t
        + (6 * (A : K) ^ 2 + 3 * (c3 : K) * (A : K) * (B : K) + (c2 : K) * (B : K) ^ 2) * t ^ 2
        + (4 * (A : K) + (c3 : K) * (B : K)) * t ^ 3 + t ^ 4 := by
    simp only [evq, ht]
    ring
  rw [hroot, zero_mul] at key
  have e1 := mul_nonneg h1K ht0
  have e2 := mul_nonneg h2K (pow_nonneg ht0 2)
  have e3 := mul_nonneg h3K (pow_nonneg ht0 3)
  have e4 := pow_nonneg ht0 4
  linarith

theorem ZnOf_lt_of_cert {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : St) (E : St → Prop) (hE0 : ¬ E 0)
    (hEs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → E s → E (stepG c s d))
    (chk : St → Bool) (hchk : ∀ s, chk s = true → E s)
    (trap : List St) (live : List (St × ℕ)) (p q : ℕ)
    (hcert : certOK c chk trap live p q = true) (hp : 0 < p) (hq : 0 < q)
    (hT : taylorOK c (4 * (q : ℤ)) (p : ℤ) = true)
    (β : K) (hβ : 0 < β) (hroot : evq c β = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((ZnOf (quartic c) n : ℕ) : K) < (4 / β) ^ n := by
  have h1 := ZnOf_le_of_cert c E hE0 hEs chk hchk trap live p q hcert n
  have hqK : (0 : K) < (q : K) := by exact_mod_cast hq
  have hpK : (0 : K) < (p : K) := by exact_mod_cast hp
  have h2 : ((ZnOf (quartic c) n : ℕ) : K) * (q : K) ^ n ≤ (p : K) ^ n := by
    rw [mul_comm]
    exact_mod_cast h1
  have hle : ((ZnOf (quartic c) n : ℕ) : K) ≤ ((p : K) / (q : K)) ^ n := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hqK n)).mpr h2
  have hlt0 := root_lt_of_taylor c (4 * (q : ℤ)) (p : ℤ) hT β hroot
  have hlt1 : (p : K) * β < 4 * (q : K) := by
    push_cast at hlt0
    exact hlt0
  have hlt : (p : K) / (q : K) < 4 / β := by
    rw [div_lt_div_iff₀ hqK hβ]
    exact hlt1
  have h0 : (0 : K) ≤ (p : K) / (q : K) := by positivity
  have hn0 : n ≠ 0 := by omega
  exact lt_of_le_of_lt hle (pow_lt_pow_left₀ hlt h0 hn0)

end CoincidenceCount
