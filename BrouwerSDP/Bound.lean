module
public import BrouwerSDP.Johnson

@[expose] public section
/- Copyright 2026 Romain Kocupyr.
   SPDX-License-Identifier: Apache-2.0 -/

open Finset
namespace BrouwerSDP
set_option maxHeartbeats 1500000
private theorem pick {α : Type} {S : Finset α} {k : ℕ} (h : k ≤ S.card) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = k := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,card_empty⟩
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨T,ht,t⟩ := ih (S := S.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hn : x ∉ T := fun a => (mem_erase.mp (ht a)).1 rfl
    exact ⟨insert x T,insert_subset hx (ht.trans (erase_subset _ _)), by rw [card_insert_of_notMem hn,t]⟩

variable {C : Finset W}

theorem sqFloor (z k : ℤ) : (2*k+1)*z-k*(k+1) ≤ z*z := by
  rcases le_or_gt z k with e|e
  · nlinarith
  · have : k+1 ≤ z := by omega
    nlinarith

theorem balance (D : Finset W) (S : Finset (Fin 26)) (k w : ℤ)
    (hw : ∀ y ∈ D, ∑ i ∈ S, bit y i = w) :
    (2*k+1)*(D.card*w) - S.card*(k*(k+1)) ≤
      ∑ i ∈ S, (∑ y ∈ D, bit y i)*(∑ y ∈ D, bit y i) := by
  have t := sum_le_sum (s := S) (fun i _ => sqFloor (∑ y ∈ D, bit y i) k)
  rw [sum_sub_distrib, ← mul_sum, sum_comm, sum_congr rfl hw, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at t
  exact t

theorem shell (h : Valid C) (x : W) (hx : x ∈ C) :
    (C.filter (fun y => ov x y = 3)).card ≤ 10 := by
  by_contra! hbig
  obtain ⟨D,hd,hs⟩ := pick (show 11 ≤
    (C.filter fun y => ov x y = 3).card by omega)
  have hc : ∀ y ∈ D, y ∈ C := fun y hy => (mem_filter.mp (hd hy)).1
  have hv : ∀ y ∈ D, ov x y = 3 := fun y hy => (mem_filter.mp (hd hy)).2
  have p := balance D (support x) 2 3 (by
    intro y hy; rw [inside, hv y hy]; norm_num)
  have q := balance D (support x)ᶜ 7 9 (by
    intro y hy; rw [outside h x y (hc y hy), hv y hy]; norm_num)
  rw [split_sum, card_compl, h.2 x hx, hs] at q
  rw [h.2 x hx, hs] at p
  have up : ∑ i, (∑ y ∈ D, bit y i)*(∑ y ∈ D, bit y i) ≤ (792:ℤ) := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    have row : ∀ y ∈ D, (∑ i, ∑ z ∈ D, bit y i * bit z i) ≤ (72:ℤ) := by
      intro y hy
      rw [sum_comm]
      simp_rw [ovSum]
      calc
        _ ≤ ∑ z ∈ D, (6 + if y = z then (6:ℤ) else 0) := by
          refine sum_le_sum fun z hz => ?_
          split
          · next e => subst z; rw [ov_self,h.2 y (hc y hy)]; norm_num
          · next e => have := sep h y (hc y hy) z (hc z hz) e; omega
        _ = 72 := by simp [sum_add_distrib, hy, hs]
    have swap : ∀ y ∈ D, (∑ i, ∑ z ∈ D, bit z i * bit y i) ≤ (72:ℤ) := by
      intro y hy
      simp_rw [show ∀ i z, bit z i * bit y i = bit y i * bit z i from fun _ _ => mul_comm _ _]
      exact row y hy
    apply le_trans (sum_le_sum swap)
    simp [hs]
  norm_num at p q
  linarith only [p,q,up]

theorem cut_nonneg (h : Valid C) (size : C.card = 83) (x : W) (hx : x ∈ C) :
    0 ≤ ∑ y ∈ C, ∑ z ∈ C, cut (ov x y) (ov x z) := by
  have e : ∑ y ∈ C, eq12 (ov x y) = 1 := by
    rw [sum_eq_single_of_mem x hx]
    · simp [eq12, ov_self, h.2 x hx]
    intro y hy hn
    have := sep h x hx y hy (Ne.symm hn)
    exact if_neg (by omega)
  have m : ∑ y ∈ C, mark (ov x y) = ((C.filter fun y => ov x y = 3).card : ℤ) := by
    simp [mark, ← sum_filter]
  have u := shell h x hx
  have v : (0:ℤ) ≤ ∑ y ∈ C, mark (ov x y) := by rw [m]; positivity
  have w : ∑ y ∈ C, mark (ov x y) ≤ 10 := by rw [m]; omega
  have e' : ∑ y ∈ C, (83 * eq12 (ov x y) - 1) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, e]; simp [size]
  simp only [cut, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
    sum_const, nsmul_eq_mul, size, e]
  push_cast
  nlinarith [mul_nonneg v (sub_nonneg.mpr w)]

theorem cyclic_sum {α : Type} (D : Finset α) (f : α → α → α → ℤ) :
    (∑ x ∈ D, ∑ y ∈ D, ∑ z ∈ D, f y z x) = ∑ x ∈ D, ∑ y ∈ D, ∑ z ∈ D, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem impossible (h : Valid C) (size : C.card = 83) : False := by
  let f := fun (x y z : W) => score (ov x y) (ov x z) (ov y z) (tri x y z)
  have lo : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, f x y z := by
    refine sum_nonneg fun x hx => ?_
    have u := (blocks h x hx).total
    simp only [sum_sub_distrib] at u
    exact (cut_nonneg h size x hx).trans (sub_nonneg.mp u)
  have ne : C.Nonempty := card_pos.mp (by omega)
  have bad : (∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C,
      (f x y z + f y z x + f z x y)) < 0 := by
    refine sum_neg (fun x hx => sum_neg (fun y hy => sum_neg (fun z hz => ?_) ne) ne) ne
    have v := cyc_neg h x hx y hy z hz
    unfold cyc at v
    unfold f
    rw [← tri_rot x y z, ← tri_rot y z x, ← tri_rot x y z,
      ov_comm x z, ov_comm y x, ov_comm z y, add_right_comm]
    exact v
  simp only [sum_add_distrib] at bad
  rw [cyclic_sum C (fun x y z => f y z x), cyclic_sum C f] at bad
  linarith

theorem A_26_12_12 {M : ℕ} (H : IsConstantWeightCode 26 12 12 M) : M ≤ 82 := by
  obtain ⟨C,hc,hd,hw⟩ := H
  by_contra! hn
  obtain ⟨D,sub,sz⟩ := pick (show 83 ≤ C.card by omega)
  exact impossible (C := D) ⟨fun x hx y hy => hd x (sub hx) y (sub hy),
    fun x hx => hw x (sub hx)⟩ sz

end BrouwerSDP
