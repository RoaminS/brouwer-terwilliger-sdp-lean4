module
public import BrouwerSDP.Cube

@[expose] public section
/- Copyright 2026 Romain Kocupyr.
   SPDX-License-Identifier: Apache-2.0 -/

open Finset
namespace BrouwerSDP
set_option maxHeartbeats 1500000
abbrev Coord := Option (Fin 17)
def signB (x : B) : Coord → ℤ
  | none => 1
  | some i => if x i = true then -1 else 1

def pol (f : Coord → ℤ) : ℕ → Finset Coord → ℤ
  | 0, _ => 1
  | k+1, S => ∑ i ∈ S, f i * pol f k (S.erase i)

theorem odd_square {C : Finset B} (hc : C.card = 341)
    (u : B → ℤ) (hu : ∀ x, u x = 1 ∨ u x = -1) :
    1 ≤ ∑ y ∈ C, ∑ z ∈ C, u y * u z := by
  simp only [← mul_sum, ← sum_mul]
  have h : ∑ y ∈ C, u y = ∑ y ∈ C, (1 - 2 * (if u y = -1 then (1:ℤ) else 0)) := by
    refine sum_congr rfl fun y _ => ?_
    rcases hu y with e|e <;> simp [e]
  rw [sum_sub_distrib, ← mul_sum, sum_const, hc, nsmul_eq_mul] at h
  have ne : ∑ y ∈ C, u y ≠ 0 := by omega
  rcases lt_or_gt_of_ne ne with a|a
  · have : (∑ y ∈ C, u y) ≤ -1 := by omega
    nlinarith
  · have : 1 ≤ ∑ y ∈ C, u y := by omega
    nlinarith

def prodB (x y : B) (i : Coord) := signB x i * signB y i
theorem char_pos {C : Finset B} (hc : C.card = 341) (k : ℕ) (S : Finset Coord)
    (u : B → ℤ) (hu : ∀ x, u x = 1 ∨ u x = -1) :
    (S.card.descFactorial k : ℤ) ≤
      ∑ y ∈ C, ∑ z ∈ C, u y * u z * pol (prodB y z) k S := by
  induction k generalizing S u with
  | zero => simpa [pol] using odd_square hc u hu
  | succ k ih =>
    let F := fun i y z => u y * u z * (prodB y z i * pol (prodB y z) k (S.erase i))
    have v : ∀ i ∈ S, ((S.card-1).descFactorial k : ℤ) ≤
        ∑ y ∈ C, ∑ z ∈ C, F i y z := by
      intro i hi
      have e : ∀ x, signB x i = 1 ∨ signB x i = -1 := by
        intro x; cases i with
        | none => exact Or.inl rfl
        | some a => simp [signB]
      have r := ih (S.erase i) (fun x => u x * signB x i) (by
        intro x; rcases hu x with a|a <;> rcases e x with b|b <;> simp [a,b])
      rw [card_erase_of_mem hi] at r
      refine r.trans_eq (sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_)
      unfold F prodB; ring
    simp only [pol, mul_sum]
    change _ ≤ ∑ y ∈ C, ∑ z ∈ C, ∑ i ∈ S, F i y z
    simp_rw [show ∀ y, (∑ z ∈ C, ∑ i ∈ S, F i y z) =
      ∑ i ∈ S, ∑ z ∈ C, F i y z from fun _ => sum_comm]
    rw [sum_comm]
    refine le_trans ?_ (sum_le_sum v)
    cases e : S.card with
    | zero => simp [sum_const,e]
    | succ n => rw [Nat.succ_descFactorial_succ]; simp [sum_const,e,mul_comm]

theorem eval4 (f : Coord → ℤ) (hf : ∀ i, f i * f i = 1) :
    let t := ∑ i, f i
    pol f 2 univ = t^2-18 ∧ pol f 4 univ = t^4-100*t^2+864 := by
  have a : ∀ S : Finset Coord, pol f 1 S = ∑ i ∈ S, f i := by
    intro S; simp [pol]
  have b : ∀ S : Finset Coord, pol f 2 S = (∑ i ∈ S, f i)^2-S.card := by
    intro S
    rw [pol]
    have v : ∀ i ∈ S, f i * pol f 1 (S.erase i) = f i * (∑ j ∈ S, f j) - 1 := by
      intro i hi
      rw [a, sum_erase_eq_sub hi, mul_sub, hf]
    rw [sum_congr rfl v, sum_sub_distrib, ← sum_mul]; simp [sq]
  have c : ∀ S : Finset Coord, S.card = 17 →
      pol f 3 S = (∑ i ∈ S, f i)^3-49*(∑ i ∈ S, f i) := by
    intro S hs
    rw [pol]
    let t := ∑ j ∈ S, f j
    have v : ∀ i ∈ S, f i * pol f 2 (S.erase i) = f i * (t^2-15) - 2*t := by
      intro i hi
      rw [b, sum_erase_eq_sub hi, card_erase_of_mem hi, hs]
      change f i * ((t-f i)^2 - ((17-1:ℕ):ℤ)) = _
      norm_num
      linear_combination (f i - 2*t) * hf i
    rw [sum_congr rfl v, sum_sub_distrib, ← sum_mul, sum_const, hs, nsmul_eq_mul]
    unfold t; norm_num; ring
  have N : (univ : Finset Coord).card = 18 := by simp [Coord]
  let t := ∑ j, f j
  constructor
  · rw [b,N]; norm_num
  rw [pol]
  have v : ∀ i ∈ (univ : Finset Coord), f i * pol f 3 (univ.erase i) =
      f i * (t^3-46*t) + (48-3*t^2) := by
    intro i hi
    rw [c _ (by rw [card_erase_of_mem hi,N]), sum_erase_eq_sub hi]
    change f i * ((t-f i)^3-49*(t-f i)) = _
    linear_combination (-f i^2 + 3*t*f i + 48 - 3*t^2) * hf i
  rw [sum_congr rfl v, sum_add_distrib, ← sum_mul, sum_const, N, nsmul_eq_mul]
  unfold t; norm_num; ring

def poly (d : ℕ) : ℤ := let t := 18 - 2*(d:ℤ); t^4-40*t^2+144
theorem identityB (x y : B) :
    pol (prodB x y) 4 univ + 60 * pol (prodB x y) 2 univ + 360 = poly (distB x y) := by
  have u := eval4 (prodB x y) (by
    intro i
    cases i with
    | none => rfl
    | some i => unfold prodB; simp only [signB]; cases x i <;> cases y i <;> decide)
  have e : ∑ i, prodB x y i = 18 - 2*(distB x y : ℤ) := by
    rw [Fintype.sum_option]
    have a : ∀ i, prodB x y (some i) = 1 - 2*(if x i ≠ y i then (1:ℤ) else 0) := by
      intro i; unfold prodB; simp only [signB]; cases x i <;> cases y i <;> decide
    simp only [a,sum_sub_distrib, ← mul_sum, ← sum_filter]
    simp [prodB,signB,distB]
    all_goals ring
  rw [u.1,u.2,e]
  unfold poly; ring

end BrouwerSDP
