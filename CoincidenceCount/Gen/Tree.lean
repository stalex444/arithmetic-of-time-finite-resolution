module
public import CoincidenceCount.Gen.Pair

@[expose] public section
/-!
# CoincidenceCount.Gen.Tree

THE CHECKER WITH TREE LOOKUP.  The same certificate as `certOK` (CoincidenceCount/Gen/Cert.lean), with the live states
and the trap held in binary search trees instead of lists, so that a membership test costs a path of the
tree instead of a scan of the list.  Soundness does NOT use the search-tree invariant: a lookup that
succeeds proves membership whatever the shape of the tree; a badly ordered tree can only make the Boolean
check fail.  Same conclusion as `cert_bound`, through the same `fullWalksG_weighted_bound`.
-/

open Polynomial

namespace CoincidenceCount

/-- Lexicographic order on states, as a `Bool`. -/
def ltSt (a b : St) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && (decide (a.2.1 < b.2.1) || (decide (a.2.1 = b.2.1)
    && (decide (a.2.2.1 < b.2.2.1) || (decide (a.2.2.1 = b.2.2.1) && decide (a.2.2.2 < b.2.2.2))))))

/-- A binary tree of states, each with a natural number (its weight; `0` in a trap tree). -/
inductive STree where
  | leaf : STree
  | node : STree → St → ℕ → STree → STree

namespace STree

def find : STree → St → Option ℕ
  | leaf, _ => none
  | node l k v r, s => if s = k then some v else if ltSt s k then find l s else find r s

def has (t : STree) (s : St) : Bool := (t.find s).isSome

def wt (t : STree) (s : St) : ℕ := (t.find s).getD 0

/-- `s` is the key of some node of the tree. -/
def Mem (s : St) : STree → Prop
  | leaf => False
  | node l k _ r => Mem s l ∨ k = s ∨ Mem s r

def all (p : St → Bool) : STree → Bool
  | leaf => true
  | node l k _ r => all p l && p k && all p r

def size : STree → ℕ
  | leaf => 0
  | node l _ _ r => size l + 1 + size r

theorem mem_of_find : ∀ (t : STree) (s : St) (v : ℕ), t.find s = some v → Mem s t
  | leaf, s, v, h => by simp [find] at h
  | node l k w r, s, v, h => by
    unfold find at h
    show Mem s l ∨ k = s ∨ Mem s r
    by_cases h1 : s = k
    · exact Or.inr (Or.inl h1.symm)
    · rw [if_neg h1] at h
      by_cases h2 : ltSt s k = true
      · rw [if_pos h2] at h
        exact Or.inl (mem_of_find l s v h)
      · rw [if_neg h2] at h
        exact Or.inr (Or.inr (mem_of_find r s v h))

theorem mem_of_has (t : STree) (s : St) (h : t.has s = true) : Mem s t := by
  unfold has at h
  cases hf : t.find s with
  | none =>
    rw [hf] at h
    simp at h
  | some v => exact mem_of_find t s v hf

theorem all_of_mem (p : St → Bool) : ∀ (t : STree), t.all p = true → ∀ s, Mem s t → p s = true
  | leaf, _, s, hs => False.elim hs
  | node l k v r, h, s, hs => by
    simp only [all, Bool.and_eq_true] at h
    obtain ⟨⟨hl, hk⟩, hr⟩ := h
    have hs' : Mem s l ∨ k = s ∨ Mem s r := hs
    rcases hs' with hs' | hs' | hs'
    · exact all_of_mem p l hl s hs'
    · rw [← hs']
      exact hk
    · exact all_of_mem p r hr s hs'

end STree

def okDeadT (chk : St → Bool) (trap : STree) (s : St) : Bool := trap.has s || chk s

def okLiveT (chk : St → Bool) (trap live : STree) (s : St) : Bool :=
  live.has s || okDeadT chk trap s

def certOKT (c : St) (chk : St → Bool) (trap live : STree) (p q : ℕ) : Bool :=
  (trap.all fun s => decide (s ≠ 0))
    && (trap.all fun s =>
      okDeadT chk trap (stepG c s 0) && okDeadT chk trap (stepG c s 1)
        && okDeadT chk trap (stepG c s (-1)))
    && (live.all fun s =>
      okLiveT chk trap live (stepG c s 0) && okLiveT chk trap live (stepG c s 1)
        && okLiveT chk trap live (stepG c s (-1))
        && decide (q * (2 * live.wt (stepG c s 0) + live.wt (stepG c s 1)
              + live.wt (stepG c s (-1))) ≤ p * live.wt s))
    && live.has 0 && decide (0 < live.wt 0)

theorem cert_boundT (c : St) (E : St → Prop) (hE0 : ¬ E 0)
    (hEs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → E s → E (stepG c s d))
    (chk : St → Bool) (hchk : ∀ s, chk s = true → E s)
    (trap live : STree) (p q : ℕ) (hcert : certOKT c chk trap live p q = true) (n : ℕ) :
    q ^ n * fullWalksG c n 0 ≤ p ^ n := by
  simp only [certOKT, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨h0, htrap⟩, hlive⟩, hz⟩, hu⟩ := hcert
  have h0' := STree.all_of_mem _ trap h0
  have htrap' := STree.all_of_mem _ trap htrap
  have hlive' := STree.all_of_mem _ live hlive
  have hok : ∀ s, okDeadT chk trap s = true → (STree.Mem s trap ∨ E s) := by
    intro s h
    simp only [okDeadT, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (STree.mem_of_has trap s h)
    · exact Or.inr (hchk s h)
  have hDs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → (STree.Mem s trap ∨ E s) →
      (STree.Mem (stepG c s d) trap ∨ E (stepG c s d)) := by
    intro s d hd hs
    rcases hs with hs | hs
    · have h := htrap' s hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨a0, a1⟩, a2⟩ := h
      rcases hd with rfl | rfl | rfl
      · exact hok _ a0
      · exact hok _ a1
      · exact hok _ a2
    · exact Or.inr (hEs s d hd hs)
  have hD0 : ¬ (STree.Mem (0 : St) trap ∨ E 0) := by
    rintro (h | h)
    · have h1 := h0' 0 h
      simp at h1
    · exact hE0 h
  have hD := fullWalksG_eq_zero_of_closed c (fun s => STree.Mem s trap ∨ E s) hD0 hDs
  have hokL : ∀ s, okLiveT chk trap live s = true →
      (STree.Mem s live ∨ (STree.Mem s trap ∨ E s)) := by
    intro s h
    simp only [okLiveT, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inl (STree.mem_of_has live s h)
    · exact Or.inr (hok s h)
  have hLs : ∀ s d, (d = 0 ∨ d = 1 ∨ d = -1) → STree.Mem s live →
      (STree.Mem (stepG c s d) live ∨ (STree.Mem (stepG c s d) trap ∨ E (stepG c s d))) := by
    intro s d hd hs
    have h := hlive' s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨l0, l1⟩, l2⟩, -⟩ := h
    rcases hd with rfl | rfl | rfl
    · exact hokL _ l0
    · exact hokL _ l1
    · exact hokL _ l2
  have hLu : ∀ s, STree.Mem s live →
      q * (2 * live.wt (stepG c s 0) + live.wt (stepG c s 1) + live.wt (stepG c s (-1)))
        ≤ p * live.wt s := by
    intro s hs
    have h := hlive' s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  have hb := fullWalksG_weighted_bound c (fun s => STree.Mem s trap ∨ E s)
    (fun s => STree.Mem s live) live.wt p q hD hLs hLu n 0
    (Or.inl (STree.mem_of_has live 0 hz))
  have hb' : (q ^ n * fullWalksG c n 0) * live.wt 0 ≤ p ^ n * live.wt 0 := by
    calc (q ^ n * fullWalksG c n 0) * live.wt 0
        = q ^ n * (fullWalksG c n 0 * live.wt 0) := by ring
      _ ≤ p ^ n * live.wt 0 := hb
  exact Nat.le_of_mul_le_mul_right hb' hu

/-- From a bound `qⁿ · Zₙ ≤ pⁿ` and the Taylor test at `4q/p` to `Zₙ < (4/β)ⁿ`. -/
theorem ZnOf_lt_of_nat_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : St) (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hT : taylorOK c (4 * (q : ℤ)) (p : ℤ) = true)
    (β : K) (hβ : 0 < β) (hroot : evq c β = 0) (n : ℕ) (hn : 1 ≤ n)
    (h1 : q ^ n * ZnOf (quartic c) n ≤ p ^ n) :
    ((ZnOf (quartic c) n : ℕ) : K) < (4 / β) ^ n := by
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

/-! ## Rows with tree lookup -/

/-- Real tests only. -/
def rowOKT (c : St) (tests : List RealTest) (trap live : STree) (p q : ℕ) : Bool :=
  (tests.all fun t => t.rootOK c) && certOKT c (chkReal tests) trap live p q
    && decide (0 < p) && decide (0 < q) && taylorOK c (4 * (q : ℤ)) (p : ℤ)

/-- Real tests and one pair test. -/
def rowOKPT (c : St) (tests : List RealTest) (P : PairTest) (trap live : STree) (p q : ℕ) : Bool :=
  (tests.all fun t => t.rootOK c) && certOKT c (chkRP tests P) trap live p q
    && decide (0 < p) && decide (0 < q) && taylorOK c (4 * (q : ℤ)) (p : ℤ)

theorem ZnOf_le_of_rowOKT (c : St) (tests : List RealTest) (trap live : STree) (p q : ℕ)
    (h : rowOKT c tests trap live p q = true) (n : ℕ) : q ^ n * ZnOf (quartic c) n ≤ p ^ n := by
  simp only [rowOKT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htests, hcert⟩, hp⟩, hq⟩, hT⟩ := h
  rw [ZnOf_quartic_eq_fullWalksG]
  exact cert_boundT c (EReal c) (EReal_zero c) (fun s d hd hs => EReal_step c s d hd hs)
    (chkReal tests) (chkReal_sound c tests htests) trap live p q hcert n

theorem ZnOf_lt_of_rowOKT {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : St) (tests : List RealTest) (trap live : STree) (p q : ℕ)
    (h : rowOKT c tests trap live p q = true)
    (β : K) (hβ : 0 < β) (hroot : evq c β = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((ZnOf (quartic c) n : ℕ) : K) < (4 / β) ^ n := by
  have h1 := ZnOf_le_of_rowOKT c tests trap live p q h n
  simp only [rowOKT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, -⟩, hp⟩, hq⟩, hT⟩ := h
  exact ZnOf_lt_of_nat_bound c p q hp hq hT β hβ hroot n hn h1

theorem ZnOf_le_of_rowOKPT (c : St) (tests : List RealTest) (P : PairTest) (trap live : STree)
    (p q : ℕ) (hP : ∃ t m : ℝ, P.Encl c t m) (h : rowOKPT c tests P trap live p q = true)
    (n : ℕ) : q ^ n * ZnOf (quartic c) n ≤ p ^ n := by
  simp only [rowOKPT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨htests, hcert⟩, hp⟩, hq⟩, hT⟩ := h
  rw [ZnOf_quartic_eq_fullWalksG]
  exact cert_boundT c (fun s => EReal c s ∨ EPair c P s)
    (fun h0 => h0.elim (EReal_zero c) (EPair_zero c P))
    (fun s d hd hs => hs.elim (fun h1 => Or.inl (EReal_step c s d hd h1))
      (fun h1 => Or.inr (EPair_step c P s d hd h1)))
    (chkRP tests P) (chkRP_sound c tests P htests hP) trap live p q hcert n

theorem ZnOf_lt_of_rowOKPT {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : St) (tests : List RealTest) (P : PairTest) (trap live : STree) (p q : ℕ)
    (hP : ∃ t m : ℝ, P.Encl c t m) (h : rowOKPT c tests P trap live p q = true)
    (β : K) (hβ : 0 < β) (hroot : evq c β = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((ZnOf (quartic c) n : ℕ) : K) < (4 / β) ^ n := by
  have h1 := ZnOf_le_of_rowOKPT c tests P trap live p q hP h n
  simp only [rowOKPT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, -⟩, hp⟩, hq⟩, hT⟩ := h
  exact ZnOf_lt_of_nat_bound c p q hp hq hT β hβ hroot n hn h1

end CoincidenceCount
