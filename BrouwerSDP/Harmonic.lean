module
public import BrouwerSDP.Base

@[expose] public section
/- Copyright 2026 Romain Kocupyr.
   SPDX-License-Identifier: Apache-2.0 -/

open Finset
namespace BrouwerSDP

def h1 (m a b g : ℤ) := m*g-a*b
def h2 (m a b g : ℤ) := (m-1)*(m-2)*g*(g-1)-2*(m-1)*(a-1)*(b-1)*g+a*(a-1)*b*(b-1)

variable {α ι : Type} {C : Finset α}
variable (S : Finset ι) (Y : α → ι → ℤ) (m : ℤ) (a : α → ℤ) (g : α → α → ℤ)
variable (hm : (S.card : ℤ) = m) (ha : ∀ y ∈ C, ∑ i ∈ S, Y y i = a y)
variable (hg : ∀ y ∈ C, ∀ z ∈ C, ∑ i ∈ S, Y y i * Y z i = g y z)
include hm ha hg

theorem first {J : α → α → ℤ} (mp : 0 < m) (p : Pos C J) :
    Pos C (fun y z => h1 m (a y) (a z) (g y z) * J y z) := by
  let F := fun i y => m * Y y i - a y
  apply Pos.cancel m mp
  apply (Pos.sumF S _ (fun i _ => p.weight (F i))).congr
  intro y hy z hz
  change (∑ i ∈ S, F i y * F i z * J y z) = _
  rw [← sum_mul]
  have e : ∀ i, F i y * F i z = m^2 * (Y y i * Y z i) -
      m*a z*Y y i - m*a y*Y z i + a y*a z := by intro; unfold F; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, hm, ha y hy, ha z hz, hg y hy z hz, h1]
  ring

variable [DecidableEq ι]
theorem second (mp : 2 < m) (hb : ∀ y i, Y y i * Y y i = Y y i) :
    Pos C (fun y z => h2 m (a y) (a z) (g y z)) := by
  let D := (m-1)*(m-2)
  let F := fun y i j => if i = j then (0 : ℤ) else
    D*(Y y i*Y y j) - (m-1)*(a y-1)*(Y y i + Y y j) + a y*(a y-1)
  have sym : ∀ y i j, F y i j = F y j i := by
    intro y i j
    unfold F
    by_cases h : i = j
    · subst j; rfl
    simp only [if_neg h, if_neg (Ne.symm h)]
    ring
  have row : ∀ y ∈ C, ∀ i ∈ S, ∑ j ∈ S, F y i j = 0 := by
    intro y hy i hi
    have e : ∀ j, F y i j = D*(Y y i*Y y j) - (m-1)*(a y-1)*(Y y i + Y y j) +
        a y*(a y-1) - (if i = j then D*Y y i -
        (m-1)*(a y-1)*(Y y i + Y y i) + a y*(a y-1) else 0) := by
      intro j
      by_cases h : i = j
      · subst j; simp [F, hb]
      · simp [F, h]
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      hm, ha y hy, sum_ite_eq, if_pos hi]
    unfold D
    ring
  apply Pos.cancel D (by unfold D; exact mul_pos (by omega) (by omega))
  have ps : Pos C (fun y z => ∑ i ∈ S, ∑ j ∈ S, F y i j * F z i j) := by
    apply Pos.sumF
    intro i _
    apply Pos.sumF
    intro j _
    simpa only [mul_one] using (Pos.one C).weight (fun y => F y i j)
  apply ps.congr
  intro y hy z hz
  have col : ∀ j ∈ S, ∑ i ∈ S, F y i j = 0 := by
    intro j hj
    simp_rw [show ∀ i, F y i j = F y j i from fun i => sym y i j]
    exact row y hy j hj
  have e : ∀ i j, F y i j * F z i j =
      D * (F y i j * (Y z i * Y z j)) -
      (m-1)*(a z-1)*(Y z i * F y i j) - (m-1)*(a z-1)*(Y z j * F y i j) +
      a z*(a z-1)*F y i j := by
    intro i j
    unfold F
    split <;> ring
  have r1 : ∑ i ∈ S, ∑ j ∈ S, Y z i * F y i j = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [← mul_sum, row y hy i hi, mul_zero]
  have r2 : ∑ i ∈ S, ∑ j ∈ S, Y z j * F y i j = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    rw [← mul_sum, col j hj, mul_zero]
  have r3 : ∑ i ∈ S, ∑ j ∈ S, F y i j = 0 := sum_eq_zero (row y hy)
  have e2 : ∀ i j, F y i j * (Y z i * Y z j) =
      D * ((Y y i * Y z i) * (Y y j * Y z j)) -
      (m-1)*(a y-1)*((Y y i * Y z i)*Y z j) -
      (m-1)*(a y-1)*(Y z i*(Y y j * Y z j)) +
      a y*(a y-1)*(Y z i*Y z j) -
      (if i = j then D*(Y y i * Y z i) - 2*(m-1)*(a y-1)*(Y y i * Y z i) +
        a y*(a y-1)*Y z i else 0) := by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [F, if_true, mul_mul_mul_comm (Y y i) (Y z i) (Y y i) (Y z i),
        hb, mul_assoc (Y y i) (Y z i) (Y z i)]
      rw [← mul_assoc (Y z i) (Y y i), mul_comm (Y z i) (Y y i),
          mul_assoc (Y y i) (Y z i), hb]
      ring
    · simp only [F, if_neg h]; ring
  have r4 : ∑ i ∈ S, ∑ j ∈ S, F y i j * (Y z i * Y z j) =
      h2 m (a y) (a z) (g y z) := by
    have u : ∀ i ∈ S, (∑ j ∈ S, F y i j * (Y z i * Y z j)) =
        D*((Y y i * Y z i)*g y z) - (m-1)*(a y-1)*((Y y i * Y z i)*a z) -
        (m-1)*(a y-1)*(Y z i*g y z) + a y*(a y-1)*(Y z i*a z) -
        (D*(Y y i * Y z i) - 2*(m-1)*(a y-1)*(Y y i * Y z i) +
        a y*(a y-1)*Y z i) := by
      intro i hi
      simp only [e2, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq, if_pos hi,
        hg y hy z hz, ha z hz]
    rw [sum_congr rfl u]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ha z hz, hg y hy z hz]
    unfold h2 D
    ring
  have sc (b : ℤ) (f : ι → ι → ℤ) :
      (∑ i ∈ S, ∑ j ∈ S, b * f i j) = b * ∑ i ∈ S, ∑ j ∈ S, f i j := by
    simp only [mul_sum]
  simp only [e, sum_sub_distrib, sum_add_distrib, sc, r4, r3, r2, r1, mul_zero, sub_zero, add_zero]

end BrouwerSDP
