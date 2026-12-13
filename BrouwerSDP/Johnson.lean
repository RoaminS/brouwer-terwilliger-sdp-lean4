module
public import BrouwerSDP.Certificate

@[expose] public section
/- Copyright 2026 Romain Kocupyr.
   SPDX-License-Identifier: Apache-2.0 -/

open Finset
namespace BrouwerSDP
set_option maxHeartbeats 1500000
abbrev W := Word 26
def Valid (C : Finset W) := Good C 12 ∧ ∀ x ∈ C, (support x).card = 12

variable {C : Finset W} (h : Valid C)
theorem inside (x y : W) : ∑ i ∈ support x, bit y i = (ov x y : ℤ) := by
  rw [← ovSum]
  unfold support
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  unfold bit
  cases x i <;> simp

theorem three (x y z : W) : ∑ i ∈ support x, bit y i * bit z i = (tri x y z : ℤ) := by
  have e : support x ∩ (support y ∩ support z) =
      (support x).filter (fun i => y i = true ∧ z i = true) := by
    ext; simp [support, and_assoc]
  unfold tri
  rw [e]
  simp [bit, ← ite_and, and_comm]

theorem split_sum (x : W) (f : Fin 26 → ℤ) :
    ∑ i ∈ (support x)ᶜ, f i = (∑ i, f i) - ∑ i ∈ support x, f i := by
  have u := sum_add_sum_compl (support x) f
  omega

theorem tri_rot (x y z : W) : tri x y z = tri y z x := by
  unfold tri
  rw [inter_comm (support x), inter_assoc]

include h
theorem outside (x y : W) (hy : y ∈ C) :
    ∑ i ∈ (support x)ᶜ, bit y i = 12 - (ov x y : ℤ) := by
  rw [split_sum, wtSum, inside, h.2 y hy]; norm_num

theorem sep (x : W) (hx : x ∈ C) (y : W) (hy : y ∈ C) (hn : x ≠ y) : ov x y ≤ 6 := by
  have a := h.1 x hx y hy hn
  have b := dist_eq x y
  rw [h.2 x hx, h.2 y hy] at b
  omega

theorem possible (x : W) (hx : x ∈ C) (y : W) (hy : y ∈ C) : ov x y ∈ choices := by
  by_cases e : x = y
  · subst y; simp [ov_self, h.2 x hx, choices]
  have u := sep h x hx y hy e
  simp [choices]; omega

omit h in
theorem common (x y z : W) : tri x y z ≤ ov x y :=
  card_le_card (by intro i hi; simp at hi ⊢; tauto :
    support x ∩ (support y ∩ support z) ⊆ support x ∩ support y)

theorem union_le (x : W) (hx : x ∈ C) (y z : W) :
    ov x y + ov z x ≤ 12 + tri x y z := by
  have u := card_union_add_card_inter (support x ∩ support y) (support x ∩ support z)
  have v : ((support x ∩ support y) ∪ (support x ∩ support z)).card ≤ 12 :=
    (card_le_card (by intro i hi; simp at hi ⊢; tauto :
      (support x ∩ support y) ∪ (support x ∩ support z) ⊆ support x)).trans (h.2 x hx).le
  have e : (support x ∩ support y) ∩ (support x ∩ support z) =
      support x ∩ (support y ∩ support z) := by ext; simp; tauto
  rw [e] at u
  rw [ov_comm z x]; unfold ov tri; omega

theorem cyc_neg (x : W) (hx : x ∈ C) (y : W) (hy : y ∈ C) (z : W) (hz : z ∈ C) :
    cyc (ov x y) (ov z x) (ov y z) (tri x y z) < 0 := by
  have a := common x y z
  have b := common y z x
  have c := common z x y
  have d := union_le h x hx y z
  have e := union_le h y hy z x
  have f := union_le h z hz x y
  rw [← tri_rot x y z] at b e
  rw [← tri_rot y z x, ← tri_rot x y z] at c f
  have u := card_union_add_card_inter (support x) (support y)
  have v := card_union_add_card_inter (support x ∪ support y) (support z)
  have t := card_union_add_card_inter (support x ∩ support z) (support y ∩ support z)
  have l : (support x ∪ support y ∪ support z).card ≤ 26 := by
    simpa using card_le_univ (support x ∪ support y ∪ support z)
  have i1 : (support x ∪ support y) ∩ support z =
      (support x ∩ support z) ∪ (support y ∩ support z) := by ext; simp; tauto
  have i2 : (support x ∩ support z) ∩ (support y ∩ support z) =
      support x ∩ (support y ∩ support z) := by ext; simp
  rw [i1, h.2 z hz, inter_comm (support x) (support z)] at v
  rw [i2, inter_comm (support x) (support z)] at t
  rw [h.2 x hx, h.2 y hy] at u
  have k : ov x y ≤ 12 := (card_le_card inter_subset_left).trans (h.2 x hx).le
  apply checked _ _ _ _ (possible h x hx y hy) (possible h z hz x hx)
    (possible h y hy z hz) (by omega)
  unfold ov tri at *
  omega

theorem blocks (x : W) (hx : x ∈ C) :
    Pos C (fun y z => score (ov x y) (ov x z) (ov y z) (tri x y z) -
      cut (ov x y) (ov x z)) := by
  have m : ((support x).card : ℤ) = 12 := by rw [h.2 x hx]; norm_num
  have n : ((support x)ᶜ.card : ℤ) = 14 := by
    rw [card_compl, h.2 x hx]; norm_num
  let a := fun y => (ov x y : ℤ)
  let b := fun y => 12 - a y
  let t := fun y z => (tri x y z : ℤ)
  let r := fun y z => (ov y z : ℤ) - t y z
  have ha : ∀ y ∈ C, ∑ i ∈ support x, bit y i = a y := fun y _ => inside x y
  have hb : ∀ y ∈ C, ∑ i ∈ (support x)ᶜ, bit y i = b y := outside h x
  have ht : ∀ y ∈ C, ∀ z ∈ C, ∑ i ∈ support x, bit y i * bit z i = t y z :=
    fun y _ z _ => three x y z
  have hr : ∀ y ∈ C, ∀ z ∈ C, ∑ i ∈ (support x)ᶜ, bit y i * bit z i = r y z := by
    intro y _ z _
    rw [split_sum, ovSum, three]
  have sq : ∀ (y : W) i, bit y i * bit y i = bit y i := by
    intro y i; unfold bit; split <;> decide
  have p := first _ _ _ _ _ m ha ht (by decide) (Pos.one C)
  have q := first _ _ _ _ _ n hb hr (by decide) (Pos.one C)
  simp only [mul_one] at p q
  have pq := first _ _ _ _ _ m ha ht (by decide) q
  have pp := second _ _ _ _ _ m ha ht (by decide) sq
  have qq := second _ _ _ _ _ n hb hr (by decide) sq
  have H := (((((gram_pos (Pos.one C) (ov x) L0).add (gram_pos p (ov x) L1)).add
    (gram_pos q (ov x) L2)).add (gram_pos pp (ov x) L3)).add
    (gram_pos qq (ov x) L4)).add (gram_pos pq (ov x) L5)
  apply (H.add H).congr
  intro y _ z _
  simp only [score, a,b,t,r,add_sub_cancel_right,two_mul]

end BrouwerSDP
