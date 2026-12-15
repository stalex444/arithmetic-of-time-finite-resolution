module
public import Mathlib
@[expose] public section
namespace Resolution
open Polynomial

/-- A monic integral quartic with constant −1 can split into monic quadratics
only with opposite unit constants. The other three coefficients then satisfy
a difference-of-squares identity. -/
theorem irreducible_four (f : ℤ[X]) (hm : f.Monic) (hd : f.natDegree = 4)
    (h0 : f.coeff 0 = -1) (hpos : f.eval 1 ≠ 0) (hneg : f.eval (-1) ≠ 0)
    (ht : (f.coeff 3)^2 - (f.coeff 1)^2 ≠ 4 * f.coeff 2) : Irreducible f := by
  have hn : f ≠ 1 := by intro h; simp [h] at hd
  rw [hm.irreducible_iff_lt_natDegree_lt hn,hd]
  intro q hq hdeg hdvd
  obtain ⟨r,hr⟩ := hdvd
  have hc : q.coeff 0 * r.coeff 0 = -1 := by rw [hr] at h0; simpa [coeff_mul] using h0
  have hu : IsUnit (q.coeff 0) := isUnit_of_mul_isUnit_left (hc.symm ▸ (isUnit_one.neg : IsUnit (-1:ℤ)))
  have hs := Int.isUnit_iff.mp hu
  rw [Finset.mem_Ioc] at hdeg
  obtain ⟨h1,h2⟩ := hdeg
  interval_cases he : q.natDegree
  · have hh : f.eval (-q.coeff 0) = 0 := by
      rw [hr, eval_mul, hq.eq_X_add_C he]
      simp
    rcases hs with hx|hx
    · rw [hx] at hh; exact hneg hh
    · rw [hx, neg_neg] at hh; exact hpos hh
  · have hrm : r.Monic := hq.of_mul_monic_left (hr ▸ hm)
    have hr2 : r.natDegree = 2 := by
      have hx : q.natDegree + r.natDegree = 4 := by rw [← hq.natDegree_mul hrm, ← hr,hd]
      omega
    have q2 : q.coeff 2 = 1 := he ▸ hq.coeff_natDegree
    have r2 : r.coeff 2 = 1 := hr2 ▸ hrm.coeff_natDegree
    have q3 : q.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have r3 : r.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    apply ht
    rw [hr]
    simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.reduceSub, q2,r2,q3,r3]
    rcases hs with hx | hx
    · have hy : r.coeff 0 = -1 := by rw [hx] at hc; simpa using hc
      rw [hx,hy]
      ring
    · have hy : r.coeff 0 = 1 := by rw [hx] at hc; linarith
      rw [hx,hy]
      ring

end Resolution
