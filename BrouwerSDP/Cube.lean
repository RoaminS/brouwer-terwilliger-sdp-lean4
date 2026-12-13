module
public import BrouwerSDP.Base

@[expose] public section
/- Copyright 2026 Romain Kocupyr.
   SPDX-License-Identifier: Apache-2.0 -/

open Finset
namespace BrouwerSDP
set_option maxHeartbeats 1500000
abbrev B := Word 17
def flip (x : B) : B := fun i => if i = 0 then !(x i) else x i
def evenize (x : B) : B := if (support x).card % 2 = 0 then x else flip x
theorem parity (x : B) : (support (evenize x)).card % 2 = 0 := by
  unfold evenize
  split
  · assumption
  have E : ∑ i, bit (flip x) i = (∑ i, bit x i) +
      (∑ i : Fin 17, if i = 0 then 1 - 2*bit x 0 else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i = 0
    · subst i; unfold bit flip; simp only [if_true]; cases x 0 <;> decide
    · simp [bit, flip,h]
  rw [wtSum, wtSum] at E
  simp at E
  omega

theorem away (x : B) (i : Fin 17) (h : i ≠ 0) : evenize x i = x i := by
  unfold evenize; split <;> simp [flip,h]

theorem even_sep {x y : B} (hd : 6 ≤ distB x y) : 6 ≤ distB (evenize x) (evenize y) := by
  let T := univ.filter (fun i => evenize x i ≠ evenize y i)
  have sub : univ.filter (fun i => x i ≠ y i) ⊆ insert 0 T := by
    intro i hi
    by_cases e : i = 0
    · simp [e]
    · simp [T, away x i e, away y i e, e, (mem_filter.mp hi).2]
  have b := (card_le_card sub).trans (card_insert_le 0 T)
  change distB x y ≤ distB (evenize x) (evenize y) + 1 at b
  have := dist_eq (evenize x) (evenize y)
  have px := parity x
  have py := parity y
  omega

theorem reduce_even {M : ℕ} (H : IsBinaryCode 17 6 M) :
    ∃ C : Finset B, C.card = M ∧ Good C 6 ∧ ∀ x ∈ C, (support x).card % 2 = 0 := by
  obtain ⟨C,hc,g⟩ := H
  refine ⟨C.image evenize, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn, hc]
    intro x hx y hy e
    by_contra hn
    have := even_sep (g x hx y hy hn)
    rw [e] at this
    simp [distB] at this
  · intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact even_sep (g u hu v hv (fun e => ne (congrArg evenize e)))
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact parity u

def agree (x y : B) := univ.filter fun i => x i = y i
theorem agree_size (x y : B) : (agree x y).card + distB x y = 17 := by
  simpa [agree,distB] using card_filter_add_card_filter_not (s := univ) (fun i => x i = y i)

theorem agree_diff (x y z : B) :
    distB y z + 2 * (agree x y ∩ agree x z).card =
      (agree x y).card + (agree x z).card := by
  have e : ∀ i, (if y i ≠ z i then 1 else 0) +
      2 * (if x i = y i ∧ x i = z i then 1 else 0) =
      (if x i = y i then 1 else 0) + (if x i = z i then 1 else 0) := by
    intro i; cases x i <;> cases y i <;> cases z i <;> decide
  have v := sum_congr (s₁ := (univ : Finset (Fin 17))) rfl (fun i _ => e i)
  have u : agree x y ∩ agree x z = univ.filter (fun i => x i = y i ∧ x i = z i) := by
    ext; simp [agree]
  rw [u]
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul, Nat.cast_id, mul_one] at v
  exact v

def bonus (d : ℕ) : ℤ := if d = 14 then 1 else if d = 16 then 5 else 0
theorem pack {C : Finset B} (h : Good C 6) (x : B) : ∑ y ∈ C, bonus (distB x y) ≤ 5 := by
  let D := C.filter fun y => distB x y = 14 ∨ distB x y = 16
  have sub : D ⊆ C := filter_subset _ _
  have small : ∀ y ∈ D, (agree x y).card ≤ 3 := by
    intro y hy; have := (mem_filter.mp hy).2; have := agree_size x y; omega
  have val : (∑ y ∈ C, bonus (distB x y)) = ∑ y ∈ D, bonus (distB x y) := by
    symm
    apply sum_subset sub
    intro y hy hn
    simp [D,hy] at hn
    simp [bonus,hn]
  rw [val]
  by_cases ex : ∃ y ∈ D, distB x y = 16
  · obtain ⟨y,hy,ey⟩ := ex
    rw [sum_eq_single_of_mem y hy]
    · simp [bonus,ey]
    intro z hz ne
    have := h z (sub hz) y (sub hy) ne
    have := agree_diff x z y
    have := agree_size x y
    have := small z hz
    omega
  push Not at ex
  have hd : ∀ y ∈ D, distB x y = 14 :=
    fun y hy => (mem_filter.mp hy).2.resolve_right (ex y hy)
  have hj : Set.PairwiseDisjoint (↑D) (agree x) := by
    intro y hy z hz ne
    have := agree_diff x y z
    have := h y (sub hy) z (sub hz) ne
    have := small y hy
    have := small z hz
    have u : (agree x y ∩ agree x z).card = 0 := by omega
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp u)
  have t := card_le_univ (D.biUnion (agree x))
  rw [card_biUnion hj, sum_congr rfl (show ∀ y ∈ D, (agree x y).card = 3 from by
    intro y hy; have := hd y hy; have := agree_size x y; omega)] at t
  simp at t
  rw [sum_congr rfl (show ∀ y ∈ D, bonus (distB x y) = 1 from by
    intro y hy; simp [bonus, hd y hy])]
  simp
  all_goals omega

end BrouwerSDP
