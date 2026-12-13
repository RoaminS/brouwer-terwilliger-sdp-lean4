module
public import Mathlib

@[expose] public section
/- Copyright 2026 Romain Kocupyr.
   SPDX-License-Identifier: Apache-2.0 -/

open Finset
namespace BrouwerSDP
abbrev Word (n : ℕ) := Fin n → Bool
def support {n : ℕ} (x : Word n) := univ.filter (fun i => x i = true)
def distB {n : ℕ} (x y : Word n) := (univ.filter (fun i => x i ≠ y i)).card
def Good {n : ℕ} (C : Finset (Word n)) (d : ℕ) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ distB x y
def IsBinaryCode (n d M : ℕ) : Prop :=
  ∃ C : Finset (Word n), C.card = M ∧ Good C d
def IsConstantWeightCode (n d w M : ℕ) : Prop :=
  ∃ C : Finset (Word n), C.card = M ∧ Good C d ∧ ∀ x ∈ C, (support x).card = w

def centred {α β ι ρ : Type} (X C : Finset α) (R : Finset ρ) (B : Finset β)
    (I : Finset ι) (D : ρ → ℚ) (L : β → ρ → ℚ) (φ : α → α → β → ι → ℚ) : ℚ :=
  ∑ x ∈ X, ∑ y ∈ C, ∑ z ∈ C, ∑ r ∈ R, ∑ i ∈ I,
    D r * (∑ b ∈ B, L b r * φ x y b i) * (∑ b ∈ B, L b r * φ x z b i)

theorem centred_pos {α β ι ρ : Type} (X C : Finset α) (R : Finset ρ)
    (B : Finset β) (I : Finset ι) (D : ρ → ℚ) (L : β → ρ → ℚ)
    (φ : α → α → β → ι → ℚ) (hD : ∀ r ∈ R, 0 ≤ D r) :
    0 ≤ centred X C R B I D L φ := by
  unfold centred
  refine sum_nonneg fun x _ => ?_
  simp_rw [show ∀ y, (∑ z ∈ C, ∑ r ∈ R, ∑ i ∈ I,
      D r * (∑ b ∈ B, L b r * φ x y b i) * (∑ b ∈ B, L b r * φ x z b i)) =
      ∑ r ∈ R, ∑ z ∈ C, ∑ i ∈ I,
      D r * (∑ b ∈ B, L b r * φ x y b i) * (∑ b ∈ B, L b r * φ x z b i)
      from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_nonneg fun r hr => ?_
  let f := fun y i => ∑ b ∈ B, L b r * φ x y b i
  change 0 ≤ ∑ y ∈ C, ∑ z ∈ C, ∑ i ∈ I, D r * f y i * f z i
  simp_rw [show ∀ y, (∑ z ∈ C, ∑ i ∈ I, D r * f y i * f z i) =
    ∑ i ∈ I, ∑ z ∈ C, D r * f y i * f z i from fun _ => sum_comm]
  rw [sum_comm]
  refine sum_nonneg fun i _ => ?_
  simp only [← mul_sum, ← sum_mul]
  nlinarith [mul_nonneg (hD r hr) (sq_nonneg (∑ y ∈ C, f y i))]

def triLDL {α β ι ρ : Type} (C : Finset α) (R : Finset ρ) (B : Finset β)
    (I : Finset ι) (D : ρ → ℚ) (L : β → ρ → ℚ) (φ : α → α → β → ι → ℚ) : ℚ :=
  ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ r ∈ R, ∑ i ∈ I,
    D r * (∑ b ∈ B, L b r * φ x y b i) * (∑ b ∈ B, L b r * φ x z b i)

theorem terwilliger_ldl {α β ι ρ : Type} (C : Finset α) (R : Finset ρ)
    (B : Finset β) (I : Finset ι) (D : ρ → ℚ) (L : β → ρ → ℚ)
    (φ : α → α → β → ι → ℚ) (hD : ∀ r ∈ R, 0 ≤ D r) :
    0 ≤ triLDL C R B I D L φ := by
  exact centred_pos C C R B I D L φ hD

def harmonic {n k : ℕ} (x y : Word n) (i : ℕ) (u : Fin k → Fin n × Fin n) : ℚ :=
  if distB x y = i then
    ∏ j, ((if x (u j).1 ≠ y (u j).1 then (1:ℚ) else 0) -
           (if x (u j).2 ≠ y (u j).2 then (1:ℚ) else 0))
  else 0

def projected {n k : ℕ} (X C : Finset (Word n)) (B : Finset ℕ)
    (I : Word n → Finset (Fin k → Fin n × Fin n)) (R : Finset ℕ)
    (D : ℕ → ℚ) (L : ℕ → ℕ → ℚ) : ℚ :=
  ∑ x ∈ X, ∑ y ∈ C, ∑ z ∈ C, ∑ r ∈ R, ∑ u ∈ I x,
    D r * (∑ i ∈ B, L i r * harmonic x y i u) * (∑ i ∈ B, L i r * harmonic x z i u)

theorem schrijver_projection {n k : ℕ} (X C : Finset (Word n)) (B : Finset ℕ)
    (I : Word n → Finset (Fin k → Fin n × Fin n)) (R : Finset ℕ)
    (D : ℕ → ℚ) (L : ℕ → ℕ → ℚ) (hD : ∀ r ∈ R, 0 ≤ D r) :
    0 ≤ projected X C B I R D L := by
  unfold projected
  refine sum_nonneg fun x _ => ?_
  simpa only [centred, sum_singleton] using
    centred_pos ({x} : Finset (Word n)) C R B (I x) D L harmonic hD

variable {α ι : Type} {C : Finset α} {K J : α → α → ℤ}
def Pos (C : Finset α) (K : α → α → ℤ) :=
  ∀ u : α → ℤ, 0 ≤ ∑ y ∈ C, ∑ z ∈ C, u y * u z * K y z

theorem Pos.one (C : Finset α) : Pos C (fun _ _ => 1) := by
  intro u
  simp only [mul_one, ← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

theorem Pos.add (h : Pos C K) (j : Pos C J) : Pos C (fun y z => K y z + J y z) := by
  intro u
  simp only [mul_add, sum_add_distrib]
  exact add_nonneg (h u) (j u)

theorem Pos.weight (h : Pos C K) (f : α → ℤ) :
    Pos C (fun y z => f y * f z * K y z) := by
  intro u
  simp_rw [show ∀ y z, u y * u z * (f y * f z * K y z) =
    (u y * f y) * (u z * f z) * K y z from fun _ _ => by ring]
  exact h (fun y => u y * f y)

theorem Pos.sumF (S : Finset ι) (f : ι → α → α → ℤ)
    (h : ∀ i ∈ S, Pos C (f i)) : Pos C (fun y z => ∑ i ∈ S, f i y z) := by
  intro u
  simp only [mul_sum]
  simp_rw [show ∀ y, (∑ z ∈ C, ∑ i ∈ S, u y * u z * f i y z) =
    ∑ i ∈ S, ∑ z ∈ C, u y * u z * f i y z from fun _ => sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun i hi => h i hi u

theorem Pos.congr (h : Pos C K) (e : ∀ y ∈ C, ∀ z ∈ C, K y z = J y z) : Pos C J := by
  intro u
  convert h u using 1
  exact sum_congr rfl fun y hy => sum_congr rfl fun z hz => by rw [e y hy z hz]

theorem Pos.cancel (a : ℤ) (ha : 0 < a) (h : Pos C (fun y z => a * K y z)) : Pos C K := by
  intro u
  have t := h u
  simp_rw [show ∀ y z, u y * u z * (a * K y z) = a * (u y * u z * K y z)
    from fun _ _ => by ring, ← mul_sum] at t
  exact nonneg_of_mul_nonneg_right t ha

theorem Pos.total (h : Pos C K) : 0 ≤ ∑ y ∈ C, ∑ z ∈ C, K y z := by
  simpa using h (fun _ => 1)

variable {n : ℕ}
def bit (x : Word n) (i : Fin n) : ℤ := if x i = true then 1 else 0
def ov (x y : Word n) := (support x ∩ support y).card
def tri (x y z : Word n) := (support x ∩ (support y ∩ support z)).card

theorem wtSum (x : Word n) : ∑ i, bit x i = ((support x).card : ℤ) := by
  simp [bit, support, ← sum_filter]

theorem ovSum (x y : Word n) : ∑ i, bit x i * bit y i = (ov x y : ℤ) := by
  have e : support x ∩ support y = univ.filter (fun i => x i = true ∧ y i = true) := by
    ext; simp [support]
  unfold ov
  rw [e]
  simp [bit, ← ite_and, and_comm]

theorem dist_eq (x y : Word n) :
    (distB x y : ℤ) = (support x).card + ((support y).card : ℤ) - 2 * ov x y := by
  rw [← wtSum, ← wtSum, ← ovSum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  unfold distB
  have h : ∀ i, bit x i + bit y i - 2 * (bit x i * bit y i) =
      if x i ≠ y i then (1:ℤ) else 0 := by
    intro i; unfold bit; cases x i <;> cases y i <;> decide
  simp_rw [h]
  rw [← sum_filter]; simp

theorem ov_comm (x y : Word n) : ov x y = ov y x := by simp [ov, inter_comm]
theorem ov_self (x : Word n) : ov x x = (support x).card := by simp [ov]

end BrouwerSDP
