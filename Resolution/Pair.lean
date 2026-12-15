module
public import Resolution.Reverse
public import Resolution.Reading
public import Resolution.Quartic
public import Resolution.S6
@[expose] public section
namespace Resolution

theorem known_matches {β : ℝ} {K n m : ℕ} (h : Resolves β K)
    (hn : 0 < n) (hm : 0 < m) (hK : K ≤ m) (t : ℝ) :
    seenP β n m t = exactP β n := by
  have he := (threshold h m hm).mpr hK n hn t
  have e : (fun w : Word n × Word n => label β m t w.1 = label β m t w.2) =
      (fun w : Word n × Word n => value β w.1 = value β w.2) := by
    funext w
    exact propext (he w.1 w.2)
  unfold seenP exactP
  rw [e]

theorem pair_bound (x s : ℝ) (hx : 0 < x) (fx : x^4-x-1=0)
    (hs : 0 < s) (fs : s^4-s^3-1=0) (n m : ℕ) (hn : 0 < n) (hm : 81 ≤ m)
    (t t' : ℝ) :
    seenP s n m t' / seenP x n m t ≤ 7*m*(885/1000:ℝ)^n := by
  rw [known_matches (S6.resolves s hs fs) hn (by omega) hm, ← match_count x s hx fx hs fs]
  exact (fadeQ x hx fx n m hn (by omega) t).2.2.2.1

end Resolution
