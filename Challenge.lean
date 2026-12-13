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

def triLDL {α β ι ρ : Type} (C : Finset α) (R : Finset ρ) (B : Finset β)
    (I : Finset ι) (D : ρ → ℚ) (L : β → ρ → ℚ) (φ : α → α → β → ι → ℚ) : ℚ :=
  ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ r ∈ R, ∑ i ∈ I,
    D r * (∑ b ∈ B, L b r * φ x y b i) * (∑ b ∈ B, L b r * φ x z b i)

theorem terwilliger_ldl {α β ι ρ : Type} (C : Finset α) (R : Finset ρ)
    (B : Finset β) (I : Finset ι) (D : ρ → ℚ) (L : β → ρ → ℚ)
    (φ : α → α → β → ι → ℚ) (hD : ∀ r ∈ R, 0 ≤ D r) :
    0 ≤ triLDL C R B I D L φ := by sorry

theorem A_26_12_12 {M : ℕ} (H : IsConstantWeightCode 26 12 12 M) : M ≤ 82 := by sorry
theorem A_17_6 {M : ℕ} (H : IsBinaryCode 17 6 M) : M ≤ 340 := by sorry
theorem A_18_6 {M : ℕ} (H : IsBinaryCode 18 6 M) : M ≤ 680 := by sorry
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
    0 ≤ projected X C B I R D L := by sorry
end BrouwerSDP
