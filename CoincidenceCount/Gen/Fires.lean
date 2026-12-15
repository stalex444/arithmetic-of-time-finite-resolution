module
public import CoincidenceCount.Gen.Lower

@[expose] public section
/-!
# CoincidenceCount.Gen.Fires

THE LOWER DIRECTION ("the test fires"), general.  New file; no earlier file is changed.
  * `walksA step n s`: weighted walks of length `n` from `s` to `0` when the three edges out of a state `s`
    are `step s 0` (weight 2), `step s 1`, `step s (-1)` (weight 1), for an ARBITRARY step function on
    `St = ℤ⁴`.  `fullWalksG c = walksA (stepG c)` (`fullWalksG_eq_walksA`).
  * `walksA_zero_le_ZnOf`: for ANY `f : ℤ[X]` (no hypothesis on `f`), if `step` follows `h ↦ X·h + d`
    modulo `f` (`X·toP s + d = toP (step s d) + f·R`) and `toP 0 = 0`, then `walksA step n 0 ≤ ZnOf f n`:
    every listed walk is a genuine coincidence.  Only this direction is proved here (no exactness, no trap).
  * `firesOKT` (a `Bool`) and `walksA_weighted_lower`: a tree of states with weights `u` (a RIGHT vector,
    `a·u(s) ≤ b·(2u(s₀) + u(s₁) + u(s₋₁))`, weight `0` off the tree) and a tree of depths to `0` (every state
    is `0` or has a successor one level down) give `aⁿ·u(s) ≤ bⁿ·U·walksA step (D + n) s`.
  * `ZnOf_lower_of_firesOKT`: `aⁿ·u(0) ≤ bⁿ·(U·ZnOf f (D + n))`.
  * `fire_nat`, `fire_field`, `ZnOf_fires_at`: with a rational lower bound `P/Qd ≤ β` and ONE inequality
    between explicit naturals, `(4/β)^(D+N) < ZnOf f (D+N)` in any linearly ordered field.
  * `bernoulli_nat`, `pow_ineq_of_linear`: that inequality from a LINEAR one (Bernoulli), for rows whose
    margin is too thin for the power to be evaluated.
  * Degrees 2, 3, 4: `quadratic c`, `cubic c` (and `quartic c` of CoincidenceCount/Gen/ZnOf.lean) with their step
    functions `step2`, `step3`, `stepG` on the same state type (unused coordinates are `0`).
-/

open Polynomial

namespace CoincidenceCount

/-! ## Walks under an arbitrary step function -/

/-- Weighted walks of length `n` from `s` to `0`: three edges out of every state, `step s 0` of weight 2
and `step s 1`, `step s (-1)` of weight 1 (first-step recursion). -/
def walksA (step : St → ℤ → St) : ℕ → St → ℕ
  | 0, s => if s = 0 then 1 else 0
  | n + 1, s => 2 * walksA step n (step s 0) + walksA step n (step s 1) + walksA step n (step s (-1))

theorem walksA_zero (step : St → ℤ → St) (s : St) : walksA step 0 s = if s = 0 then 1 else 0 := rfl

theorem walksA_succ (step : St → ℤ → St) (n : ℕ) (s : St) :
    walksA step (n + 1) s
      = 2 * walksA step n (step s 0) + walksA step n (step s 1) + walksA step n (step s (-1)) := rfl

/-- The quartic layer's `fullWalksG` is the same recursion. -/
theorem fullWalksG_eq_walksA (c : St) : ∀ (n : ℕ) (s : St), fullWalksG c n s = walksA (stepG c) n s := by
  intro n
  induction n with
  | zero =>
    intro s
    rfl
  | succ n ih =>
    intro s
    rw [fullWalksG_succ, walksA_succ, ih, ih, ih]

/-- Every walk is a genuine coincidence: if `step` follows `h ↦ X·h + d` modulo `f`, the walk count from `s`
is at most the weighted count of words at the polynomial state `toP s`.  ANY `f`. -/
theorem walksA_le_WCp (f : ℤ[X]) (toP : St → ℤ[X]) (step : St → ℤ → St) (h0 : toP 0 = 0)
    (hspec : ∀ s d, ∃ R : ℤ[X], X * toP s + C d = toP (step s d) + f * R) :
    ∀ (n : ℕ) (s : St), walksA step n s ≤ WCp f dig2 (fun _ => 1) n (toP s) := by
  intro n
  induction n with
  | zero =>
    intro s
    rw [walksA_zero]
    by_cases hs : s = 0
    · rw [ite_eq_left hs, hs, WCp_zero_pos f dig2 _ _ (by rw [h0]; exact dvd_zero f)]
    · rw [ite_eq_right hs]
      exact Nat.zero_le _
  | succ n ih =>
    intro s
    have key : ∀ d : ℤ,
        walksA step n (step s d) ≤ WCp f dig2 (fun _ => 1) n (X * toP s + C d) := by
      intro d
      obtain ⟨R, hR⟩ := hspec s d
      rw [WCp_congr f dig2 (fun _ => 1) n _ _ R hR]
      exact ih _
    have k0 := key 0
    have k1 := key 1
    have k2 := key (-1)
    rw [WCp_succ, Fintype.sum_prod_type, walksA_succ]
    simp only [Fin.sum_univ_two, one_mul]
    have e00 : dig2 (0, 0) = 0 := by decide
    have e01 : dig2 (0, 1) = -1 := by decide
    have e10 : dig2 (1, 0) = 1 := by decide
    have e11 : dig2 (1, 1) = 0 := by decide
    rw [e00, e01, e10, e11]
    omega

/-- The listed walks from `0` to `0` are counted by `ZnOf f n`: `walksA step n 0 ≤ ZnOf f n`.  ANY `f`. -/
theorem walksA_zero_le_ZnOf (f : ℤ[X]) (toP : St → ℤ[X]) (step : St → ℤ → St) (h0 : toP 0 = 0)
    (hspec : ∀ s d, ∃ R : ℤ[X], X * toP s + C d = toP (step s d) + f * R) (n : ℕ) :
    walksA step n 0 ≤ ZnOf f n := by
  have h := walksA_le_WCp f toP step h0 hspec n 0
  rwa [h0, ← ZnOf_eq_WCp] at h

/-! ## Monotonicity (the loop at `0`) and reachability -/

theorem walksA_le_succ (step : St → ℤ → St) (hz : step 0 0 = 0) :
    ∀ (n : ℕ) (s : St), walksA step n s ≤ walksA step (n + 1) s := by
  intro n
  induction n with
  | zero =>
    intro s
    by_cases hs : s = 0
    · subst hs
      have h1 : walksA step 0 (step 0 0) = 1 := by rw [hz, walksA_zero, ite_eq_left rfl]
      have h2 : walksA step 0 (0 : St) = 1 := by rw [walksA_zero, ite_eq_left rfl]
      rw [walksA_succ, h1, h2]
      omega
    · rw [walksA_zero, ite_eq_right hs]
      exact Nat.zero_le _
  | succ n ih =>
    intro s
    rw [walksA_succ step n s, walksA_succ step (n + 1) s]
    have a0 := ih (step s 0)
    have a1 := ih (step s 1)
    have a2 := ih (step s (-1))
    omega

theorem walksA_mono (step : St → ℤ → St) (hz : step 0 0 = 0) (n k : ℕ) (s : St) :
    walksA step n s ≤ walksA step (n + k) s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (walksA_le_succ step hz (n + k) s)

/-- A depth-to-`0` tree: every state is `0`, or one of its three SUCCESSORS is in the tree with a depth one
less than its own. -/
def reachToOKT (step : St → ℤ → St) (dt : STree) : Bool :=
  dt.all fun i => decide (i = 0)
    || (dt.has (step i 0) && decide (dt.wt (step i 0) + 1 = dt.wt i))
    || (dt.has (step i 1) && decide (dt.wt (step i 1) + 1 = dt.wt i))
    || (dt.has (step i (-1)) && decide (dt.wt (step i (-1)) + 1 = dt.wt i))

/-- A state of depth `k` has a walk of length `k` to `0`. -/
theorem one_le_walksA_of_reach (step : St → ℤ → St) (hz : step 0 0 = 0) (dt : STree)
    (h : reachToOKT step dt = true) :
    ∀ (k : ℕ) (i : St), STree.Mem i dt → dt.wt i = k → 1 ≤ walksA step k i := by
  have hall := STree.all_of_mem _ dt h
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have hi' := hall i hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
    rcases hi' with ((hi' | ⟨-, h1⟩) | ⟨-, h1⟩) | ⟨-, h1⟩
    · rw [hi', walksA_zero, ite_eq_left rfl]
    · omega
    · omega
    · omega
  | succ k ih =>
    intro i hi hk
    have hi' := hall i hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi'
    have key : ∀ d, (d = 0 ∨ d = 1 ∨ d = -1) → dt.has (step i d) = true →
        dt.wt (step i d) + 1 = dt.wt i → 1 ≤ walksA step (k + 1) i := by
      intro d hd hm hw
      have h1 := ih (step i d) (STree.mem_of_has dt _ hm) (by omega)
      rw [walksA_succ]
      rcases hd with rfl | rfl | rfl <;> omega
    rcases hi' with ((hi' | ⟨hm, hw⟩) | ⟨hm, hw⟩) | ⟨hm, hw⟩
    · rw [hi']
      have h2 : 1 ≤ walksA step 0 (0 : St) := by rw [walksA_zero, ite_eq_left rfl]
      have h3 := walksA_mono step hz 0 (k + 1) 0
      rw [Nat.zero_add] at h3
      exact le_trans h2 h3
    · exact key 0 (Or.inl rfl) hm hw
    · exact key 1 (Or.inr (Or.inl rfl)) hm hw
    · exact key (-1) (Or.inr (Or.inr rfl)) hm hw

/-! ## The lower certificate -/

/-- The lower certificate, a `Bool`: `dt` is a depth-to-`0` tree with no depth above `D`; every state of the
weight tree `ut` is in `dt`, has weight at most `U`, and satisfies the RIGHT lower inequality
`a·u(s) ≤ b·(2u(s₀) + u(s₁) + u(s₋₁))` (a successor outside `ut` counts with weight `0`). -/
def firesOKT (step : St → ℤ → St) (ut dt : STree) (a b U D : ℕ) : Bool :=
  reachToOKT step dt
    && (dt.all fun s => decide (dt.wt s ≤ D))
    && (ut.all fun s => dt.has s && decide (ut.wt s ≤ U)
          && decide (a * ut.wt s
              ≤ b * (2 * ut.wt (step s 0) + ut.wt (step s 1) + ut.wt (step s (-1)))))

/-- The weighted lower bound on the full graph: `aⁿ·u(s) ≤ bⁿ·U·walksA step (D + n) s` for EVERY state `s`
(`u(s) = 0` off the tree). -/
theorem walksA_weighted_lower (step : St → ℤ → St) (hz : step 0 0 = 0) (ut dt : STree) (a b U D : ℕ)
    (h : firesOKT step ut dt a b U D = true) :
    ∀ (n : ℕ) (s : St), a ^ n * ut.wt s ≤ b ^ n * (U * walksA step (D + n) s) := by
  simp only [firesOKT, Bool.and_eq_true] at h
  obtain ⟨⟨hreach, hD⟩, hu⟩ := h
  have hD' := STree.all_of_mem _ dt hD
  have hu' := STree.all_of_mem _ ut hu
  intro n
  induction n with
  | zero =>
    intro s
    simp only [pow_zero, one_mul, Nat.add_zero]
    by_cases hm : STree.Mem s ut
    · have h1 := hu' s hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨hd, hU⟩, -⟩ := h1
      have hmd := STree.mem_of_has dt s hd
      have hk : dt.wt s ≤ D := by
        have h5 := hD' s hmd
        rwa [decide_eq_true_eq] at h5
      have h2 := one_le_walksA_of_reach step hz dt hreach (dt.wt s) s hmd rfl
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
      have h3 := walksA_mono step hz (dt.wt s) j s
      rw [← hj] at h3
      calc ut.wt s ≤ U := hU
        _ = U * 1 := (Nat.mul_one U).symm
        _ ≤ U * walksA step D s := Nat.mul_le_mul_left U (le_trans h2 h3)
    · rw [STree.wt_eq_zero_of_not_mem ut s hm]
      exact Nat.zero_le _
  | succ n ih =>
    intro s
    by_cases hm : STree.Mem s ut
    · have h1 := hu' s hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨-, hineq⟩ := h1
      have i0 := ih (step s 0)
      have i1 := ih (step s 1)
      have i2 := ih (step s (-1))
      show a ^ (n + 1) * ut.wt s ≤ b ^ (n + 1) * (U * walksA step (D + n + 1) s)
      rw [walksA_succ]
      calc a ^ (n + 1) * ut.wt s = a ^ n * (a * ut.wt s) := by ring
        _ ≤ a ^ n * (b * (2 * ut.wt (step s 0) + ut.wt (step s 1) + ut.wt (step s (-1)))) :=
            Nat.mul_le_mul_left _ hineq
        _ = b * (2 * (a ^ n * ut.wt (step s 0)) + a ^ n * ut.wt (step s 1)
              + a ^ n * ut.wt (step s (-1))) := by ring
        _ ≤ b * (2 * (b ^ n * (U * walksA step (D + n) (step s 0)))
              + b ^ n * (U * walksA step (D + n) (step s 1))
              + b ^ n * (U * walksA step (D + n) (step s (-1)))) :=
            Nat.mul_le_mul_left _
              (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 i0) i1) i2)
        _ = b ^ (n + 1) * (U * (2 * walksA step (D + n) (step s 0)
              + walksA step (D + n) (step s 1) + walksA step (D + n) (step s (-1)))) := by ring
    · rw [STree.wt_eq_zero_of_not_mem ut s hm]
      simp

/-- THE LOWER BOUND, finite form, for ANY `f`: `aⁿ·u(0) ≤ bⁿ·(U·ZnOf f (D + n))`. -/
theorem ZnOf_lower_of_firesOKT (f : ℤ[X]) (toP : St → ℤ[X]) (step : St → ℤ → St) (h0 : toP 0 = 0)
    (hspec : ∀ s d, ∃ R : ℤ[X], X * toP s + C d = toP (step s d) + f * R)
    (hz : step 0 0 = 0) (ut dt : STree) (a b U D : ℕ)
    (h : firesOKT step ut dt a b U D = true) (n : ℕ) :
    a ^ n * ut.wt 0 ≤ b ^ n * (U * ZnOf f (D + n)) :=
  le_trans (walksA_weighted_lower step hz ut dt a b U D h n 0)
    (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (walksA_zero_le_ZnOf f toP step h0 hspec (D + n))))

/-! ## From the lower bound to "the test fires" -/

/-- In `ℕ`: from the lower bound at `N` and one inequality between explicit numbers,
`(4·Qd)ⁿ < Zₙ·Pⁿ` at `n = D + N`. -/
theorem fire_nat (Z : ℕ → ℕ) (a b U u0 D P Qd N : ℕ)
    (hlow : a ^ N * u0 ≤ b ^ N * (U * Z (D + N)))
    (hN : (4 * Qd) ^ (D + N) * (b ^ N * U) < a ^ N * u0 * P ^ (D + N)) :
    (4 * Qd) ^ (D + N) < Z (D + N) * P ^ (D + N) := by
  by_contra hcon
  have hle : Z (D + N) * P ^ (D + N) ≤ (4 * Qd) ^ (D + N) := not_lt.mp hcon
  have hbad : (4 * Qd) ^ (D + N) * (b ^ N * U) < (4 * Qd) ^ (D + N) * (b ^ N * U) :=
    calc (4 * Qd) ^ (D + N) * (b ^ N * U) < a ^ N * u0 * P ^ (D + N) := hN
      _ ≤ b ^ N * (U * Z (D + N)) * P ^ (D + N) := Nat.mul_le_mul_right _ hlow
      _ = (b ^ N * U) * (Z (D + N) * P ^ (D + N)) := by ring
      _ ≤ (b ^ N * U) * (4 * Qd) ^ (D + N) := Nat.mul_le_mul_left _ hle
      _ = (4 * Qd) ^ (D + N) * (b ^ N * U) := by ring
  exact lt_irrefl _ hbad

/-- In a linearly ordered field: if `P ≤ Qd·β` (so `4/β ≤ 4·Qd/P`) and `(4·Qd)ⁿ < z·Pⁿ`, then `(4/β)ⁿ < z`. -/
theorem fire_field {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z P Qd n : ℕ) (hP : 0 < P) (h : (4 * Qd) ^ n < z * P ^ n)
    (β : K) (hβ : 0 < β) (hlo : (P : K) ≤ (Qd : K) * β) : (4 / β) ^ n < (z : K) := by
  have hPK : (0 : K) < (P : K) := by exact_mod_cast hP
  have h2 : 4 / β ≤ (4 * (Qd : K)) / (P : K) := by
    rw [div_le_div_iff₀ hβ hPK]
    linarith
  have h3 : (4 / β) ^ n ≤ ((4 * (Qd : K)) / (P : K)) ^ n :=
    pow_le_pow_left₀ (by positivity) h2 n
  have h4 : ((4 * (Qd : K)) / (P : K)) ^ n < (z : K) := by
    rw [div_pow, div_lt_iff₀ (pow_pos hPK n)]
    exact_mod_cast h
  exact lt_of_le_of_lt h3 h4

/-- THE TEST FIRES AT AN EXPLICIT `n`, for ANY `f`, any linearly ordered field: from the finite lower
bound, a rational lower bound `P/Qd ≤ β`, and one inequality between explicit naturals. -/
theorem ZnOf_fires_at {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : ℤ[X]) (a b U u0 D P Qd N : ℕ)
    (hlow : ∀ n, a ^ n * u0 ≤ b ^ n * (U * ZnOf f (D + n))) (hP : 0 < P)
    (hN : (4 * Qd) ^ (D + N) * (b ^ N * U) < a ^ N * u0 * P ^ (D + N))
    (β : K) (hβ : 0 < β) (hlo : (P : K) ≤ (Qd : K) * β) :
    (4 / β) ^ (D + N) < ((ZnOf f (D + N) : ℕ) : K) :=
  fire_field (ZnOf f (D + N)) P Qd (D + N) hP
    (fire_nat (ZnOf f) a b U u0 D P Qd N (hlow N) hN) β hβ hlo

/-- Bernoulli's inequality in `ℕ`, cross-multiplied: `mᴺ·(m + N·e) ≤ m·(m + e)ᴺ`. -/
theorem bernoulli_nat (m e : ℕ) : ∀ N : ℕ, m ^ N * (m + N * e) ≤ m * (m + e) ^ N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : m * (m + (N + 1) * e) ≤ (m + e) * (m + N * e) := by
      have e1 : (m + e) * (m + N * e) = m * (m + (N + 1) * e) + N * e * e := by ring
      rw [e1]
      exact Nat.le_add_right _ _
    calc m ^ (N + 1) * (m + (N + 1) * e) = m ^ N * (m * (m + (N + 1) * e)) := by ring
      _ ≤ m ^ N * ((m + e) * (m + N * e)) := Nat.mul_le_mul_left _ hstep
      _ = (m + e) * (m ^ N * (m + N * e)) := by ring
      _ ≤ (m + e) * (m * (m + e) ^ N) := Nat.mul_le_mul_left _ ih
      _ = m * (m + e) ^ (N + 1) := by ring

/-- The power inequality of `fire_nat` from a LINEAR one (Bernoulli).  With `m = 4·b·Qd` and `a·P = m + e`
(so `θ·(P/Qd)/4 = 1 + e/m`): if `(4·Qd)^D·U·m < (m + N·e)·(u0·P^D)` then
`(4·Qd)^(D+N)·(b^N·U) < a^N·u0·P^(D+N)`. -/
theorem pow_ineq_of_linear (a b U u0 D P Qd N m e : ℕ) (hm : 0 < m) (hmdef : m = 4 * b * Qd)
    (he : a * P = m + e)
    (hlin : (4 * Qd) ^ D * U * m < (m + N * e) * (u0 * P ^ D)) :
    (4 * Qd) ^ (D + N) * (b ^ N * U) < a ^ N * u0 * P ^ (D + N) := by
  have hb := bernoulli_nat m e N
  have h3 : m * ((4 * Qd) ^ D * U * m ^ N) < m * ((m + e) ^ N * (u0 * P ^ D)) :=
    calc m * ((4 * Qd) ^ D * U * m ^ N) = m ^ N * ((4 * Qd) ^ D * U * m) := by ring
      _ < m ^ N * ((m + N * e) * (u0 * P ^ D)) := mul_lt_mul_of_pos_left hlin (pow_pos hm N)
      _ = (m ^ N * (m + N * e)) * (u0 * P ^ D) := by ring
      _ ≤ (m * (m + e) ^ N) * (u0 * P ^ D) := Nat.mul_le_mul_right _ hb
      _ = m * ((m + e) ^ N * (u0 * P ^ D)) := by ring
  have h4 : (4 * Qd) ^ D * U * m ^ N < (m + e) ^ N * (u0 * P ^ D) :=
    lt_of_mul_lt_mul_left h3 (Nat.zero_le m)
  calc (4 * Qd) ^ (D + N) * (b ^ N * U) = (4 * Qd) ^ D * U * m ^ N := by
        rw [hmdef]
        ring
    _ < (m + e) ^ N * (u0 * P ^ D) := h4
    _ = a ^ N * u0 * P ^ (D + N) := by
        rw [← he]
        ring

/-! ## Degrees 2, 3, 4 -/

/-- The monic quadratic `X² + c₁X + c₀` for `c = (c₀, c₁)`. -/
noncomputable def quadratic (c : ℤ × ℤ) : ℤ[X] := X ^ 2 + C c.2 * X + C c.1

/-- The monic cubic `X³ + c₂X² + c₁X + c₀` for `c = (c₀, c₁, c₂)`. -/
noncomputable def cubic (c : ℤ × ℤ × ℤ) : ℤ[X] := X ^ 3 + C c.2.2 * X ^ 2 + C c.2.1 * X + C c.1

/-- `h ↦ X·h + d` modulo `quadratic c`, on the states `(h₀, h₁, ·, ·)`; the last two coordinates are set to `0`. -/
def step2 (c : ℤ × ℤ) (h : St) (d : ℤ) : St := (-(c.1 * h.2.1) + d, h.1 - c.2 * h.2.1, 0, 0)

/-- `h ↦ X·h + d` modulo `cubic c`, on the states `(h₀, h₁, h₂, ·)`; the last coordinate is set to `0`. -/
def step3 (c : ℤ × ℤ × ℤ) (h : St) (d : ℤ) : St :=
  (-(c.1 * h.2.2.1) + d, h.1 - c.2.1 * h.2.2.1, h.2.1 - c.2.2 * h.2.2.1, 0)

/-- The polynomial `h₀ + h₁X` of a state (degree 2 rows). -/
noncomputable def toPoly2 (h : St) : ℤ[X] := C h.1 + C h.2.1 * X

/-- The polynomial `h₀ + h₁X + h₂X²` of a state (degree 3 rows). -/
noncomputable def toPoly3 (h : St) : ℤ[X] := C h.1 + C h.2.1 * X + C h.2.2.1 * X ^ 2

theorem toPoly2_zero : toPoly2 0 = 0 := by simp [toPoly2]

theorem toPoly3_zero : toPoly3 0 = 0 := by simp [toPoly3]

theorem step2_spec (c : ℤ × ℤ) (h : St) (d : ℤ) :
    X * toPoly2 h + C d = toPoly2 (step2 c h d) + quadratic c * C h.2.1 := by
  simp only [toPoly2, step2, quadratic, map_add, map_sub, map_mul, map_neg]
  ring

theorem step3_spec (c : ℤ × ℤ × ℤ) (h : St) (d : ℤ) :
    X * toPoly3 h + C d = toPoly3 (step3 c h d) + cubic c * C h.2.2.1 := by
  simp only [toPoly3, step3, cubic, map_add, map_sub, map_mul, map_neg]
  ring

theorem step2_zero_zero (c : ℤ × ℤ) : step2 c 0 0 = 0 := by
  obtain ⟨c0, c1⟩ := c
  show ((-(c0 * (0 : ℤ)) + 0, (0 : ℤ) - c1 * 0, (0 : ℤ), (0 : ℤ)) : St) = ((0, 0, 0, 0) : St)
  simp

theorem step3_zero_zero (c : ℤ × ℤ × ℤ) : step3 c 0 0 = 0 := by
  obtain ⟨c0, c1, c2⟩ := c
  show ((-(c0 * (0 : ℤ)) + 0, (0 : ℤ) - c1 * 0, (0 : ℤ) - c2 * 0, (0 : ℤ)) : St)
    = ((0, 0, 0, 0) : St)
  simp

/-- The finite lower bound for a monic quadratic. -/
theorem ZnOf_quadratic_lower (c : ℤ × ℤ) (ut dt : STree) (a b U D : ℕ)
    (h : firesOKT (step2 c) ut dt a b U D = true) (n : ℕ) :
    a ^ n * ut.wt 0 ≤ b ^ n * (U * ZnOf (quadratic c) (D + n)) :=
  ZnOf_lower_of_firesOKT (quadratic c) toPoly2 (step2 c) toPoly2_zero
    (fun s d => ⟨C s.2.1, step2_spec c s d⟩) (step2_zero_zero c) ut dt a b U D h n

/-- The finite lower bound for a monic cubic. -/
theorem ZnOf_cubic_lower (c : ℤ × ℤ × ℤ) (ut dt : STree) (a b U D : ℕ)
    (h : firesOKT (step3 c) ut dt a b U D = true) (n : ℕ) :
    a ^ n * ut.wt 0 ≤ b ^ n * (U * ZnOf (cubic c) (D + n)) :=
  ZnOf_lower_of_firesOKT (cubic c) toPoly3 (step3 c) toPoly3_zero
    (fun s d => ⟨C s.2.2.1, step3_spec c s d⟩) (step3_zero_zero c) ut dt a b U D h n

/-- The finite lower bound for a monic quartic (the step function `stepG` of CoincidenceCount/Gen/Count.lean). -/
theorem ZnOf_quartic_lower (c : St) (ut dt : STree) (a b U D : ℕ)
    (h : firesOKT (stepG c) ut dt a b U D = true) (n : ℕ) :
    a ^ n * ut.wt 0 ≤ b ^ n * (U * ZnOf (quartic c) (D + n)) :=
  ZnOf_lower_of_firesOKT (quartic c) toPoly (stepG c) toPoly_zero
    (fun s d => ⟨C s.2.2.2, step_specG c s d⟩) (stepG_zero_zero c) ut dt a b U D h n

end CoincidenceCount
